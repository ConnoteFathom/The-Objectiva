@echo off
rem Double-click this file to open The Objectiva in its own window.
rem The first time, it also puts a "The Objectiva" shortcut on the desktop and in the Start menu.
rem It runs with no black window and stops when you close the app window. If nothing opens,
rem %APPDATA%\Objectiva\app.log says why; "py -m objectiva app" in PowerShell shows it as it runs.
rem If this computer has no Python 3.10 or newer yet, it offers to install it (free) and says how.
setlocal
cd /d "%~dp0"
set "PY="
set "PYW="
call :find
if defined PY goto start

echo.
echo  The Objectiva needs Python (free, from python.org), version 3.10 or newer.
echo  This computer does not have it yet. It only has to be installed once.
echo.
where winget >nul 2>nul
if errorlevel 1 goto manual
choice /c YN /m " Install Python now (it asks nothing else and takes a minute or two)"
if errorlevel 2 goto manual
echo.
winget install --id Python.Python.3.13 --exact --scope user --accept-source-agreements --accept-package-agreements
call :find
if defined PY goto start
echo.
echo  If Python finished installing, close this window and double-click Start Objectiva again.
echo  If it did not, press a key: the Python download page opens instead.
pause >nul

:manual
echo.
echo  The Python download page opens now in your browser.
echo   1. Click the yellow "Download Python" button and open the file it downloads.
echo   2. On its first screen, tick "Add python.exe to PATH", then click "Install Now".
echo   3. When it says "Setup was successful", close it.
echo   4. Double-click Start Objectiva again.
echo.
start "" "https://www.python.org/downloads/"
pause
exit /b

:start
if defined PYW (
    start "" "%PYW%" -m objectiva app
    exit /b
)
"%PY%" -m objectiva app
if errorlevel 1 pause
exit /b

rem ---- Find a Python that is 3.10 or newer: the py launcher first, then python, then where
rem ---- a fresh install puts it before the PATH catches up. pythonw (no black window) beside it if there.
:find
for %%c in (py python "%LOCALAPPDATA%\Programs\Python\Launcher\py.exe") do (
    if not defined PY call :try %%c
)
if not defined PY for /d %%d in ("%LOCALAPPDATA%\Programs\Python\Python3*") do (
    if not defined PY if exist "%%~d\python.exe" call :try "%%~d\python.exe"
)
if not defined PY exit /b
for /f "usebackq delims=" %%w in (`call "%PY%" -c "import os,sys;w=os.path.join(os.path.dirname(sys.executable),'pythonw.exe');print(w if os.path.isfile(w) else '')"`) do set "PYW=%%w"
exit /b

:try
"%~1" -c "import sys;sys.exit(sys.version_info<(3,10))" >nul 2>nul
if not errorlevel 1 set "PY=%~1"
exit /b
