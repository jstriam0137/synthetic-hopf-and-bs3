{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeShiftEarly where

-- The middle rotation on the original tower restricts to the
-- operation of appending the three loops to the early tracks.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat using (ℕ; suc)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import HopfInvariantOne.Geometry.FiniteEMTower using (Observations)
open import StableProfiles using (P3)
open import TwentyRelativeDomain using (coordinates)
open import SuspendedProjectiveClass using (K)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-loop; cup-loop-zero; cup-loop-equivalence)
open import ProbeRotationColumns using (M)
import ProbeMiddleRotation
import ProbeMiddleCancellation
import ProbeFrontCapture
import ProbeEarlyData

module Over (X : Pointed₀) (o : Observations X (coordinates P3)) where
  open ProbeEarlyData.Over X o using (Early; early; Y)
  open ProbeMiddleRotation.Over X o using (F; Middle; rotate)
  open ProbeFrontCapture.Over X o using (move; delta)
  private
    module A = ProbeMiddleCancellation.Along cup-loop-equivalence cup-loop-zero using (read; loop)
    abstract
      neutral : (n : ℕ) {y : typ (K (suc n))} (p : y ≡ pt (K (suc n))) →
        p ∙ sym (cup-loop n (pt (K n))) ≡ p
      neutral n p = cong (λ z → p ∙ sym z) (cup-loop-zero n) ∙ sym (rUnit p)

  shift : (x : typ F) → Middle x → typ M → Middle x
  shift x a u = (fst a ∙ sym (cup-loop 52 (fst u))) ,
    (fst (snd a) ∙ sym (cup-loop 53 (fst (snd u)))) ,
    (snd (snd a) ∙ sym (cup-loop 54 (snd (snd u))))
  change : Early → typ M → Early
  change (x , a) u = x , shift x a u
  abstract
    reads : (y : typ Y) (u : typ M) → early (rotate y u) ≡ change (early y) u
    reads y u i = (fst (fst y) , λ j →
      neutral 45 (λ h → snd y h (0 , tt)) i j , neutral 48 (λ h → snd y h (1 , tt)) i j) ,
      snd (change (early y) u)

    adjust : (n : ℕ) {y : typ (K (suc n))} (p q : y ≡ pt (K (suc n))) →
      Σ[ v ∈ typ (K n) ] (p ∙ sym (cup-loop n v) ≡ q)
    adjust n p q = A.loop n p q , A.read n p q

    choose : (x : typ F) (a b : Middle x) → Σ[ u ∈ typ M ] (shift x a u ≡ b)
    choose x a b = (fst r , fst s , fst t) , λ i → snd r i , snd s i , snd t i
      where
      r : Σ[ v ∈ typ (K 52) ] (fst a ∙ sym (cup-loop 52 v) ≡ fst b)
      r = adjust 52 (fst a) (fst b)
      s : Σ[ v ∈ typ (K 53) ] (fst (snd a) ∙ sym (cup-loop 53 v) ≡ fst (snd b))
      s = adjust 53 (fst (snd a)) (fst (snd b))
      t : Σ[ v ∈ typ (K 54) ] (snd (snd a) ∙ sym (cup-loop 54 v) ≡ snd (snd b))
      t = adjust 54 (snd (snd a)) (snd (snd b))

    along : (x : typ F) (a b : Middle x) (q : x ≡ x) →
      let h = move {x = x} {y = x} q b
      in change (x , a) (fst (choose x a h)) ≡ (x , b)
    along x a b q = cong (λ u → x , u) (snd (choose x a (move {x = x} {y = x} q b)))
      ∙ path
      where
      path : Path Early (x , move {x = x} {y = x} q b) (x , b)
      path i = q i , compPath-filler' (cong (fst (o (2 , tt))) (cong fst q)) (fst b) (~ i) ,
        compPath-filler' (cong (fst (o (3 , tt))) (cong fst q)) (fst (snd b)) (~ i) ,
        compPath-filler' (cong (fst (o (4 , tt))) (cong fst q)) (snd (snd b)) (~ i)
