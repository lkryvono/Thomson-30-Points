# Certificates

The computational part of the proof consists of statements that Lean's kernel proves by evaluating a checker on stored
data. The checkers and the theorems that derive a mathematical statement from an accepted check are in
[LeanCode](../LeanCode). The data are 55,545 further modules of the library `T30` and 67,557 files with
natural numbers, which these modules read. With 67 GB they are too large for the repository. They are stored in
26 compressed archives with 17.2 GB together, the files of the release `certificates` of this repository.
This folder holds the SHA-256 of all archives and the program that fetches, checks and unpacks them.

| Part | Contents | Modules | Number files | Archives | MB | Main theorems |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| `Search` | The search through the triangulations of the 359 classes: the states of the search, the lists of the starting words and the triangulations that are left (`Scan30`, `Single`, `Double`) | 43,279 | 46,097 | 16 | 10,817 | `T30.Closing.hulls` |
| `Faces` | The table of lower bounds for the energy terms of a face that the search uses, and the table for the labels, both checked for all side lengths | 801 | 416 | 1 | 44 | `X3.facesPaid`, `X3.labelB` |
| `Triangulations` | The triangulations at the end of the search: the labels and the mixtures of labels that exclude all but 795 of them (`Maps30`), and the list of the remaining ones (`BoxInventory`) | 596 | 0 | 1 | 15 | `Maps30.keys` |
| `Boxes` | The boxes of edge lengths for the last 795 triangulations (`Box`), the division of the ranges of the edges into boxes (`Hull`), and the tables of lower bounds for the function of a face that all boxes use (`G1`, `G101` to `G104`, `G200` to `G203`, `G301`) | 10,193 | 21,001 | 7 | 6,273 | `T30.Assembly.Production.settled8` |
| `Other` | The matrices and polynomials of the comparison with the configuration (`N30`), the data for the large degrees (`R6`) and for adjacent vertices of degree four (`QuadK`), tables that several parts use, and the numbers that belong to modules of [LeanCode/T30](../LeanCode/T30) | 676 | 43 | 1 | 17 | `F30.tube30`, `T30.eights30`, `T30.test2_30` |

The words *class*, *label* and *box* are explained in
[AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf). The sixth column gives the size
of the archives; the largest archive is `Boxes-03.tar.xz` with 1,197 MB.

## Modules and number files

The archives contain two kinds of files.

* Lean modules (`.lean`). They are the modules `T30.Certificates.<Family>.<Name>` of the library `T30`.
* Number files (all other files). Each of them belongs to one module, lies next to it, and has the name of the module.
  The module reads it with a command of [LeanCode/T30Reader.lean](../LeanCode/T30Reader.lean), for example
  `readBook16 "Box….bin"`. The command adds definitions whose values are the natural numbers of the file. They become
  part of the compiled module, and the kernel evaluates the checkers on them.

Nobody has to trust a number file: the kernel evaluates the checks on the numbers that were read, and a wrong number can only
make a check fail. Then the module does not compile. All
modules and number files were written by programs. The programs are not part of this repository, and the proof does not
depend on them.

Lake does not know that a module reads a number file. If you change a number file by hand, change its module too or
remove the compiled files, so that Lake compiles the module again.

## Unpacking

From the root of the repository:

```sh
python3 Certificates/unpack.py
```

The program looks for the archives in the folder `Certificates/archives`. It downloads those that are not there with the
GitHub command line program (`gh release download certificates`, after `gh auth login`). Without `gh`, download the files
of the release in a browser and put them into this folder. Before the program unpacks anything, it compares every archive
with [ARCHIVES.sha256](ARCHIVES.sha256), and it stops if one is missing or differs. It needs Python 3.8 or later with
xz support.

```sh
python3 Certificates/unpack.py --from DIR   # the archives lie in the folder DIR
python3 Certificates/unpack.py --check      # compare every unpacked file with the archives, byte for byte
python3 Certificates/unpack.py --clean      # remove the unpacked files again
```

On Linux the archives can also be checked with `sha256sum -c ../ARCHIVES.sha256` in the folder `Certificates/archives`.
The file [.gitignore](../.gitignore) keeps the unpacked files out of the repository. After the unpacking and the check the
archives are not needed any more.
