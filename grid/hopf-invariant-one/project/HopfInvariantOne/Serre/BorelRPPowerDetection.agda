{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.BorelRPPowerDetection where

-- On K(F₂,1) every admissible simple-system letter reads as the
-- unique nonzero cohomology class of its tagged degree.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Bool using (true; false)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom)
open import Cubical.Cohomology.EilenbergMacLane.CupProduct using (_⌣_; ⌣-1ₕDep)
open import HopfInvariantOne.Geometry.EMModTwoEndomorphisms using (K)
import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Rings.RPinf as RP
import HopfInvariantOne.SteenrodSource.AdmissibleEvaluation as Eval
import HopfInvariantOne.Algebra.AdmissibleRPMonomials as Mon
import HopfInvariantOne.Algebra.AdmissibleWords as Ad
import HopfInvariantOne.Serre.BorelFiberTaggedCup as Raw
import HopfInvariantOne.Serre.BorelInitialWords as W
import HopfInvariantOne.Serre.BorelFiniteCoordinates as C

private
  X = typ (K 1)
  H : ℕ → Type₀
  H n = coHom n ℤ/2 X
  module P = Raw.Classes X using (Class; mul; word)
  module E = Eval.Universal 1 using (generator; fundamental; simple-system-values; module C)
  module A = Ad.At 1 zero-<suc using (word-equivalence)
Good : P.Class → Type
Good (n , x) = x ≡ RP.eRP∞^ n

private
  natural : ∀ {a b} (e : a ≡ b) → subst H e (RP.eRP∞^ a) ≡ RP.eRP∞^ b
  natural e = fromPathP (cong RP.eRP∞^ e)
  fundamental : Good (1 , E.fundamental)
  fundamental = subst Good identifies refl
    where
    identifies : Path P.Class (1 , RP.eRP∞^ 1) (1 , E.fundamental)
    identifies = sym (ΣPathP (RP.+'-suc₁ 0 , subst-filler H (RP.+'-suc₁ 0) _))
      ∙ ΣPathP (sym (PlusBis.+'-comm 0 1) , ⌣-1ₕDep {G'' = ℤ/2Ring} {A = X} 1 E.fundamental)
  squared : ∀ x → Good x → Good (E.C.cup-square x)
  squared (n , x) h = cong₂ (_⌣_ {G'' = ℤ/2Ring} {A = X} {n} {n}) h h ∙ RP.eRP∞^-comp n n
  powers : ∀ s x → Good x → Good (E.C.iterated-cup-square s x)
  powers zero x hx = hx
  powers (suc s) x hx = squared _ (powers s x hx)

letter : (v : Ad.Limited 1) → Good (E.generator (v .fst))
letter v = subst (λ u → Good (E.generator (u .fst))) (secEq A.word-equivalence v)
  (subst Good (sym (E.simple-system-values zero-<suc w s))
    (powers s (E.generator (w .fst)) (subst (λ u → Good (E.generator (u .fst))) (Mon.unique w) fundamental)))
  where
  par = invEq A.word-equivalence v
  w = par .fst
  s = par .snd

multiply : ∀ x y → Good x → Good y → Good (P.mul x y)
multiply (n , x) (m , y) hx hy = cong (subst H en) (cong₂ (_⌣_ {G'' = ℤ/2Ring} {A = X} {n} {m}) hx hy ∙ RP.eRP∞^-comp n m) ∙ natural en
  where en = PlusBis.+'≡+ n m

word : ∀ h (a : F.Fin h → ℕ) (v : F.Fin h → P.Class) (z : W.Word (C.list h a))
  → (∀ i → Good (v i)) → Good (P.word h a v z)
word zero a v tt g = refl
word (suc h) a v ((m , false) , z) g = word h (λ i → a (F.suc i)) (λ i → v (F.suc i)) z (λ i → g (F.suc i))
word (suc h) a v ((m , true) , z) g = multiply (v F.zero) _ (g F.zero) (word h (λ i → a (F.suc i)) (λ i → v (F.suc i)) z (λ i → g (F.suc i)))
