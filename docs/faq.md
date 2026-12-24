# Frequently asked questions

**Can I play games with it?**
Not in the usual sense. ratboy has no window, sound output or controller support. It runs a game from
scripted input and reports the result.

**Do you provide games or boot ROMs?**
No, and the repository never contains any. Use copies you have legally dumped from hardware you own.

**Which computers does it run on?**
x86-64 Linux, or Windows through WSL. The Rattle compiler does not run elsewhere.

**Is it verified?**
Not yet. It is written in a language that supports proofs and shaped so that it can be proved later,
but today's builds skip proof checking and no theorem about the emulator exists.

**What does "bit-for-bit identical" mean here?**
For the same input, the registers, memory and picture are exactly the same as in the reference
emulator, not merely close. It has been checked on the runs and tests described in
[Project status](status.md), not on every game.

**Why is Gambatte-Speedrun the reference?**
ratboy needs one precise definition of "correct", including for hard resets, and r717 is the one it
matches. Hardware test ROMs are used alongside it.

**What is a TAS?**
A tool-assisted speedrun: a run made by choosing the inputs frame by frame with software, instead of
playing live.

**What is Lean?**
[Lean](https://lean-lang.org) is a programming language in which you can write mathematical proofs
that a computer checks.

**Something does not work. What should I do?**
Open an issue on GitHub with the command you ran and what it printed. Do not attach games, boot ROMs
or save files.
