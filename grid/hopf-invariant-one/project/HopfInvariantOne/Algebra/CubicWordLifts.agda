{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.CubicWordLifts where

-- Normal and homogeneous lifts for scalar powers, same-slot products,
-- and two-slot words in the ordered cubic relation.
open import Cubical.Foundations.Prelude hiding (Lift; lift; lower)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_; _·_)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring.Properties using (module RingTheory)
import HopfInvariantOne.Algebra.CubicPolynomial as CP
import HopfInvariantOne.Algebra.CubicConcatenation as CC
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MilnorCubicRelations as C
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorGenerators as Gen
import HopfInvariantOne.Algebra.MilnorInternalGrading as Gr
import HopfInvariantOne.Algebra.MilnorCodegeneracies as Deg
import HopfInvariantOne.Algebra.MilnorCoassociativity as Coassoc
import HopfInvariantOne.Algebra.MilnorBigraded as B
import HopfInvariantOne.Algebra.MilnorBigradedMultiplication as BM
import HopfInvariantOne.Algebra.MilnorNormalized as Norm
import HopfInvariantOne.Algebra.MilnorProjection as MP

Lift : (n d : ℕ) (p : Full.C n .fst) → Type₀
Lift n d p = Σ[ a ∈ B.N d n .fst ] (a .fst .fst ≡ p)

pattern witness a h = a , h
cast-degree : {n d e : ℕ} {p : Full.C n .fst} → d ≡ e → Lift n d p → Lift n e p
cast-degree {n} {d} {e} {p} path (witness x e₀) = witness ((x .fst) , Gr.At.G.cast n {d = d} {e = e} path (B.asHomogeneous d n .fst x) .snd) e₀

Slot : ℕ → CP.C¹ .fst → Type₀
Slot d p = Lift 1 d (C.include₁ .fst p)
Two : ℕ → CP.C² .fst → Type₀
Two d p = Lift 2 d (C.include₂ .fst p)

xi : (j n : ℕ) → Lift 1 (MP.twoPower n · Gr.xiDegree (suc j))
  (CF.Powers.frobenius (Full.C 1) n (C.One.ξ F.zero (suc j)))
xi j n = witness ((p , funExt normal) , cong (Gr.At.G.Level.discard 1 _ .fst) (sym graded) ∙ g .snd) refl
  where
  p = CF.Powers.frobenius (Full.C 1) n (C.One.ξ F.zero (suc j))
  g = Gr.At.xiPower 1 F.zero (suc j) n
  graded = Gr.At.xiPower-underlying 1 F.zero (suc j) n ∙ Coassoc.Powers.power-as-frobenius (Full.C 1) n (C.One.ξ F.zero (suc j))
  normal : Norm.Normalized 1 p
  normal F.zero = CF.HomPowers.preserves-frobenius (Deg.codegeneracy 0 F.zero) n (C.One.ξ F.zero (suc j))
    ∙ IsCommRingHom.pres0 (Gen.F⁰.frobeniusHom n .snd)

x : (n : ℕ) → Slot (MP.twoPower n · 1) (CP.F¹.frobenius n CP.One.x)
x n = witness (xi 0 n .fst) (xi 0 n .snd ∙ sym (C.h-explicit n))

y : (n : ℕ) → Slot (MP.twoPower n · 3) (CP.F¹.frobenius n CP.One.y)
y n = witness (xi 1 n .fst) (xi 1 n .snd ∙ sym (C.adjacent-source-explicit n))

times : {d e : ℕ} {p q : CP.C¹ .fst} → Slot d p → Slot e q → Slot (d + e) (p CP.One.· q)
times {d} {e} {p} {q} (witness a h) (witness b k) = witness ((v , funExt normal) , g .snd)
  (cong₂ Gen.R¹._·_ h k ∙ sym (IsCommRingHom.pres· (C.include₁ .snd) p q))
  where
  v = a .fst .fst Gen.R¹.· b .fst .fst
  g = Gr.At.G.product 1 d e (B.asHomogeneous d 1 .fst a) (B.asHomogeneous e 1 .fst b)
  normal : Norm.Normalized 1 v
  normal F.zero = IsCommRingHom.pres· (Deg.codegeneracy 0 F.zero .snd) (a .fst .fst) (b .fst .fst)
    ∙ cong₂ (CommRingStr._·_ (Full.C 0 .snd)) (Norm.normal 1 (a .fst) F.zero) (Norm.normal 1 (b .fst) F.zero)
    ∙ RingTheory.0LeftAnnihilates (CommRing→Ring (Full.C 0)) _

pair : {d e : ℕ} {p q : CP.C¹ .fst} → Slot d p → Slot e q → Two (d + e) (CC.word₂ p q)
pair {d} {e} {p} {q} (witness a h) (witness b k) =
  witness (BM.product d e 1 1 a b) (cong₂ C.word₂ h k ∙ sym (C.include-word₂ p q))

sum : {d : ℕ} {p q : CP.C² .fst} → Two d p → Two d q → Two d (p CP.Two.+ q)
sum {d} {p} {q} (witness a h) (witness b k) =
  witness (AbGroupStr._+_ (B.N d 2 .snd) a b)
    (cong₂ (CommRingStr._+_ (Full.C 2 .snd)) h k ∙ sym (IsCommRingHom.pres+ (C.include₂ .snd) p q))
