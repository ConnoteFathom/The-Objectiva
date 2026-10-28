@echo off
rem Double-click this file to open The Objectiva in its own window.
rem The first time, it also puts a "The Objectiva" shortcut on the desktop and in the Start menu.
rem It runs with no black window and stops when you close the app window. If nothing opens,
rem %APPDATA%\Objectiva\app.log says why; "py -m objectiva app" in PowerShell shows it as it runs.
cd /d "%~dp0"
where pyw >nul 2>nul
if %errorlevel%==0 (
    start "" pyw -m objectiva app
    exit /b
)
where pythonw >nul 2>nul
if %errorlevel%==0 (
    start "" pythonw -m objectiva app
    exit /b
)
where py >nul 2>nul
if %errorlevel%==0 (
    py -m objectiva app
) else (
    python -m objectiva app
)
if errorlevel 1 pause
