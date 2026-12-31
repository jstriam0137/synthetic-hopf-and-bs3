{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module MarkedProbeRows where

-- Only the universal comparison on K(ℤ,47) × K(ℤ/2,51) uses
-- choices of representatives.  The common fibre supplies the rest
-- of the comparison by its defining paths.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_; rUnitₖ; lUnitₖ; assocₖ)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (+ₖ≡id-ℤ/2)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-loop; cup-loop∙)
open import MarkedSecondLayer using (K; H)
open import MarkedHighNull using (B)
open import TowerProbe using (G; v; x; w)
open import TowerProbeComparison using (d; part; entry)
import MarkedLoopAxis
import TowerProbeComparison as W

module A = MarkedLoopAxis.Axis G x v w
χ₀ : B →∙ K 47
χ₀ = W.I.s ∘∙ (fst , refl)
v₀ : B →∙ K 51
v₀ = snd , refl

b : (i : ℕ) → B →∙ K (d i)
b i = part χ₀ v₀ i

target : B →∙ Ω H
fst target y j i = cup-loop (d (3 + fst i)) (fst (b (3 + fst i)) y) j
snd target t j i = snd (cup-loop∙ (d (3 + fst i)) ∘∙ b (3 + fst i)) t j

private
  abstract
    cancel : (n : ℕ) (u v : EM ℤ/2 n) → u +ₖ v ≡ 0ₖ n → u ≡ v
    cancel n u v t = sym (rUnitₖ n u) ∙ cong (u +ₖ_) (sym (+ₖ≡id-ℤ/2 n v))
      ∙ assocₖ n u v v ∙ cong (_+ₖ v) t ∙ lUnitₖ n v

module From (U : Pointed₀) (p : U →∙ G) where
  open W.From U p public using (V; to-U; to-G; line)
  private
    at : (u : typ V) (i : ℕ) →
      fst (entry i) (fst to-G u) +ₖ fst (b i) (fst line u) ≡ 0ₖ (d i) →
      fst (entry i) (fst to-G u) ≡ fst (b i) (fst line u)
    at u i = cancel (d i) _ _

    all : (u : typ V) (i : Fin 8) →
      fst (entry (3 + fst i)) (fst to-G u) ≡ fst (b (3 + fst i)) (fst line u)
    all y (0 , tt) = at y 3 λ j → fst (snd y j)
    all y (1 , tt) = refl
    all y (2 , tt) = at y 5 λ j → fst (snd (snd y j))
    all y (3 , tt) = at y 6 λ j → fst (snd (snd (snd y j)))
    all y (4 , tt) = at y 7 λ j → fst (snd (snd (snd (snd y j))))
    all y (5 , tt) = at y 8 λ j → fst (snd (snd (snd (snd (snd y j)))))
    all y (6 , tt) = at y 9 λ j → fst (snd (snd (snd (snd (snd (snd y j))))))
    all y (7 , tt) = at y 10 λ j → snd (snd (snd (snd (snd (snd (snd y j))))))

  abstract
    match : A.high ∘∙ to-G ≡ target ∘∙ line
    match = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ y i j k →
      cup-loop (d (3 + fst k)) (all y k i) j)
