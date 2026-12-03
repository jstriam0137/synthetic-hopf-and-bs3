{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.StaircaseSlantReindex where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc; +-zero; isSetℕ)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import HopfInvariantOne.Geometry.NaturalStaircaseSmashLayers as Layers
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Complex
import HopfInvariantOne.Continuation.StaircaseCartesianSlotInclusion as Slot
import HopfInvariantOne.Continuation.SphericalSlantPullback as Slant
import HopfInvariantOne.Continuation.StaircaseLeftIncomingTail as Next
import HopfInvariantOne.Continuation.StaircaseSlantHeadInduction as Ind
import HopfInvariantOne.Continuation.ConsecutiveIndexTransport as Label

module At (F G : ℕ → Pointed₀) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) (a q : ℕ) where
  private module S = Slot.At F G f g using (CF; CG; one; raw; layer; slant)
  private module L = Layers.At F G f g using (module L)
  module Along (v : S₊∙ q →∙ S.CG 1) where
    private
      d = suc a
      m = d + q
      δ = L.L.V.step
      high : (k : ℕ) → coHomRed m ℤ/2 (S.layer (suc k) 0 0) → coHomRed (suc m) ℤ/2 (S.layer k 0 0)
      high k = Complex.Differential.differential (δ (suc k) 0 0) (δ k 0 0) ℤ/2 m .fst
      low : (i : ℕ) → coHomRed d ℤ/2 (S.CF (suc i)) → coHomRed (suc d) ℤ/2 (S.CF i)
      low i = Complex.Differential.differential (f (suc i)) (f i) ℤ/2 d .fst
      sl : (k j : ℕ) → coHomRed (j + q) ℤ/2 (S.CF k ⋀∙ S.CG 1) → coHomRed j ℤ/2 (S.CF k)
      sl k j = Slant.At.Along.slant (S.CF k) j q v
      Val : ℕ → Type₀
      Val i = coHomRed m ℤ/2 (S.CF i ⋀∙ S.CG 1)
      Ar : ℕ → ℕ → Type₀
      Ar k l = S.CF k ⋀∙ S.CG 1 →∙ S.layer l 0 0
      module I = Ind.At.Along F G f g a q v using (Head; extends)
      module T = Label.At Ar
      R : (k l : ℕ) → Ar k l → Ar (suc k) (suc l) → Type₀
      R k l s t = (z : coHomRed m ℤ/2 (S.layer (suc l) 0 0)) → sl k (suc d) (coHomFun∙ (suc m) s (high l z)) ≡
          low k (sl (suc k) d (coHomFun∙ m t z))
      grp ind : ℕ → ℕ
      grp p = p + 1
      ind p = Slot.advance p 0
      pr : (p : ℕ) → ind p ≡ p
      pr p = Slot.advance-add p 0
      lv : (p : ℕ) → grp p ≡ suc p
      lv p = +-suc p 0 ∙ cong suc (+-zero p)
      raw : (p : ℕ) → Ar (ind p) (grp p)
      raw p = S.raw p 1 0 0
      agrees : (p : ℕ) → T.cast (pr p) (lv p) (raw p) ≡ S.one p
      agrees p = cong (subst (Ar p) (lv p)) (cong (λ e → subst2 (λ k j → S.CF k ⋀∙ S.CG j →∙ S.layer (grp p) 0 0) (pr p) e (raw p))
        (isSetℕ 1 1 refl (+-zero 1)))
      module Step (p : ℕ) where
        jmp = Next.jump p 0
        src = raw p
        dst = subst (λ u → Ar u (suc (grp p))) jmp (raw (suc p))
        middle : I.Head → R (ind p) (grp p) src dst
        middle h z = I.extends h p 0 z ∙ cong (λ t → low (ind p) (sl (suc (ind p)) d t))
          (substCommSlice (λ u → Ar u (suc (grp p))) Val (λ i h → coHomFun∙ m h z) jmp (raw (suc p)))
        closed : I.Head → R p (suc p) (S.one p) (S.one (suc p))
        closed h = subst2 (R p (suc p)) (agrees p)
          (T.step (pr p) (lv p) jmp (pr (suc p)) (lv (suc p)) (raw (suc p)) ∙ agrees (suc p))
          (T.For.changes R (pr p) (lv p) src dst (middle h))
    abstract
      commutes : I.Head → (p : ℕ) (z : coHomRed m ℤ/2 (S.layer (suc (suc p)) 0 0)) →
        S.slant p (suc d) q v .fst (high (suc p) z) ≡ low p (S.slant (suc p) d q v .fst z)
      commutes h p = Step.closed p h
