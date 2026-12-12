{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module RelativeMeasuredCorrection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Int using (ℤ; pos; abs; abs→⊎; _·_; -_; ·Comm; ·Assoc; ·IdR)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup; negEquivℤ)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; rUnitℤ·)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base
import RelativeBottomCollapse as B
import RelativeCoverDegree as Cal
import RelativeFiveSphereCover as S
import JamesRimPrimaryLift as J
import JamesRimFiniteStage as Fin

G = π'Gr 4 J.Q.fib
U = π'Gr 4 B.C
axis = B.L.A→B 4
erase = π'∘∙Hom 4 Fin.to-three
import MeasuredCyclicGroup as Arithmetic
module Actual = Arithmetic.Groups G U (π'Gr 4 Fin.three) axis erase Cal.degree ST.∣ S.spherical-cover ∣₂ Cal.degree-cover
open Actual public using (Correction; module Measured)
