CC = gcc
CFLAGS = -std=gnu11 -D_GNU_SOURCE -O2 -g -Wall -Wextra -Wno-unused-parameter
SRC = base.c lexer.c parser.c resolver.c elaborator.c term.c core.c shape.c check.c world.c branch.c search.c \
      finding.c forms.c num.c arith.c poly.c zeroone.c words.c example.c judge.c display.c libs.c answers.c output.c hand.c main.c

all: fiker algebra.so

fiker: $(SRC) *.h
	$(CC) $(CFLAGS) -rdynamic -o $@ $(SRC) -ldl -lm

algebra.so: algebra.c *.h
	$(CC) $(CFLAGS) -fPIC -shared -o $@ algebra.c

clean:
	rm -f fiker algebra.so
