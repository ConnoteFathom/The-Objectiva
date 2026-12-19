# Notes for AI agents

Read [docs/HANDOVER.md](docs/HANDOVER.md) before changing anything. It explains the project, how the author works, the rulings already made, and the rules the tests enforce.

In short:

- Work on a branch and open a pull request. The author merges; never push to `main`.
- Run `python -m unittest` before every PR. Every Lean theorem needs a check in `tests/test_lean.py` and a row in `lean/README.md`.
- The app uses only the Python standard library and never calls an outside AI or API.
- App and doc text use American spelling and plain words.
