#!/bin/sh
# سب ٹیسٹ ایک ساتھ۔  sh all.sh [کام کا نیا فولڈر]
set -u
here=$(cd "$(dirname "$0")" && pwd); work=${1:-$(mktemp -d)}
mkdir -p "$work/ref" "$work/src" "$work/tests" "$work/asan"
# حوالہ: tests/hawala کی Python فائلیں (پرانا Python والا انجن)، جیومیٹری نہیں
cp "$here"/hawala/*.py "$work/ref/"; rm "$work"/ref/test_*.py
cp "$here"/hawala/test_*.py "$here"/hawala/misal.txt "$here"/hawala/sample.txt "$work/tests/"
cp "$here"/../src/*.c "$here"/../src/*.h "$here"/../src/Makefile "$work/src/"
echo "== بنانا"; make -s -C "$work/src" 2>"$work/build.log" || { cat "$work/build.log"; exit 1; }
# ASan + UBSan والی الگ نقل
cp "$work"/src/*.c "$work"/src/*.h "$work"/src/Makefile "$work/asan/"
make -s -C "$work/asan" CFLAGS='-std=gnu11 -D_GNU_SOURCE -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=undefined' 2>"$work/asan.log" || { cat "$work/asan.log"; exit 1; }
python3 -I "$here/corpus.py" "$work/ref" "$work/tests" "$work/programs" || exit 1
python3 -I "$here/corpus_extra.py" "$work/programs" || exit 1
echo "== 1۔ Python سے ملانا"; python3 -I "$here/compare.py" "$work/ref" "$work/src/fiker" "$work/programs" "$work/run"
echo "== 1ب۔ درستیوں کے ٹیسٹ"; python3 -I "$here/newtests.py" "$work/ref" "$work/src/fiker" "$work/newtests"
echo "== 2۔ حدیں"; python3 -I "$here/limits.py" "$work/src/fiker" "$work/limits"
echo "== 3۔ ASan + UBSan"; ASAN_OPTIONS=detect_leaks=0:exitcode=99 python3 -I "$here/memcheck.py" "$work/src/fiker" "$work/asan/fiker" "$work/programs" "$work/run-asan"
ASAN_OPTIONS=detect_leaks=0:exitcode=99 python3 -I "$here/limits.py" "$work/asan/fiker" "$work/limits-asan"
echo "== 4۔ valgrind (رساؤ اور غلط میموری، 200 پروگرام)"; python3 -I "$here/memcheck.py" "$work/src/fiker" "$work/src/fiker" "$work/programs" "$work/run-vg" --sample 200 \
  --wrap "valgrind -q --error-exitcode=99 --leak-check=full --errors-for-leak-kinds=definite --max-stackframe=2000000000"
echo "== 5۔ چار سوال"; python3 -I "$here/sawal/sawal.py" "$work/src/fiker" 2>&1 | tail -3
echo "== 6۔ ہاتھ"; python3 -I "$here/hath/hath.py" "$work/src/fiker" 2>&1 | tail -3
echo "== 6ب۔ ہاتھ، ASan + UBSan"; python3 -I "$here/hath/hath.py" "$work/asan/fiker" 2>&1 | tail -3
echo "کام کا فولڈر: $work"
