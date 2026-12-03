{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMAdmissiblePrimitive where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; zero; module PlusBis)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (+ₖ-syntax)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomFun; coHomHom; _+ₕ_)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Algebra.AdmissibleWords as W
open import HopfInvariantOne.Algebra.CubicFrobenius using (twoPower)
import HopfInvariantOne.SteenrodSource.AdmissibleEvaluation as E
import HopfInvariantOne.SteenrodSource.TotalSquares as Total
import HopfInvariantOne.Serre.BorelEMMonomialValues as Mon
open PlusBis

module At (n : ℕ) where
  X = EM ℤ/2 n
  module U = E.Universal n using (generator; fundamental; module C)
  module M = Mon.At X using (power; iterated-square; binary)
  module B = E.Construction (X × X) using (module T)
  add : X × X → X
  add z = z .fst +[ n ]ₖ z .snd
  Primitive : U.C.Class → Type₀
  Primitive (d , c) = coHomFun d add c ≡ coHomFun d fst c +ₕ coHomFun d snd c
  private
    natural : (f : X × X → X) (d i : ℕ) (c : coHom d ℤ/2 X) →
      coHomFun (i +' d) f (U.C.T.unstable d i .fst c) ≡ B.T.unstable d i .fst (coHomFun d f c)
    natural f = Total.Naturality.Maps.Bounds.natural f
    step : (i : ℕ) (v : U.C.Class) → Primitive v → Primitive (U.C.apply-square i v)
    step i (d , c) e = natural add d i c ∙ cong (B.T.unstable d i .fst) e
      ∙ IsGroupHom.pres· (B.T.unstable d i .snd) (coHomFun d fst c) (coHomFun d snd c)
      ∙ cong₂ _+ₕ_ (sym (natural fst d i c)) (sym (natural snd d i c))
  word : (w : W.Word) → Primitive (U.generator w)
  word [] = refl
  word (i ∷ w) = step i (U.generator w) (word w)
  cup-powers : (w : W.Word) (r : ℕ) → Primitive (U.C.iterated-cup-square r (U.generator w))
  cup-powers w r = subst Primitive (U.C.top-powers r w (n , U.fundamental)) (word (W.iterate-top n r w))
  private
    coincide : (r : ℕ) (v : U.C.Class) → U.C.iterated-cup-square r v ≡ M.iterated-square r v
    coincide zero v = refl
    coincide (suc r) v = cong U.C.cup-square (coincide r v)
  binary-power : (w : W.Word) (r : ℕ) → Primitive (M.power (twoPower r) (U.generator w))
  binary-power w r = subst Primitive (coincide r (U.generator w) ∙ M.binary r (U.generator w)) (cup-powers w r)
  pull : {A : Type₀} (left right : A → X) (v : U.C.Class) → Primitive v →
    coHomFun (v .fst) (λ a → left a +[ n ]ₖ right a) (v .snd)
      ≡ coHomFun (v .fst) left (v .snd) +ₕ coHomFun (v .fst) right (v .snd)
  pull {A} l r (d , c) law = chain add c ∙ cong (coHomFun d both) law
    ∙ IsGroupHom.pres· (coHomHom {G = ℤ/2} d both .snd) (coHomFun d fst c) (coHomFun d snd c)
    ∙ cong₂ _+ₕ_ (sym (chain fst c)) (sym (chain snd c))
    where
    both : A → X × X
    both a = l a , r a
    chain : (f : X × X → X) (c : coHom d ℤ/2 X) → coHomFun d (λ a → f (both a)) c ≡ coHomFun d both (coHomFun d f c)
    chain f = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl
