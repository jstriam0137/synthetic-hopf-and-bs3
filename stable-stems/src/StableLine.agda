{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=120 #-}
module StableLine where

-- The prime-five obstruction persists after thirteen more suspensions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; zero; suc; _·_)
open import Cubical.Data.Int using (abs; abs·; pos)
open import Cubical.Data.Nat.Mod using (_mod_)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Sn.Degree using (degree)
open import Cubical.HITs.Susp using (Susp∙; toSusp; congSuspEquiv)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
open import DiagonalTorus using (Line)
open import StemSeven.ProjectiveExtension using (circle; line)
open import ProjectiveThom using (module CP; module Block)
open import CrossPower using (power)
open import JoinSlots using (Q')
open import LineLiftRange using (up; lower-seven; Extend)
open import LineAdjunction using (Q)
open import LineRead using (norm)
import LineInteger
import LineSuspensions as R
import HigherLoopSuspension as H
import HigherLoopTarget as L

module A = Block 0
open import LineChart using (line-chart)

Family : Type₀
Family = (z : CP.HP 4) → Q' 14 (Line (fst z)) → typ (Ω R.B)

lowered : Family → A.Family R.Y
lowered F z = R.seal 13 {Susp∙ (Line (fst z))} {Ω R.B}
  (norm (LineAdjunction.Q 13 (Susp∙ (Line (fst z)))) R.B (F z))

marked : Family → S₊∙ 2 →∙ R.Y
marked F = R.project (norm R.V R.B (F (pt (CP.HP∙ 4))))

private
  module I = LineInteger.On L.B ((Ω^ 13) R.B) up R.coord
  u = H.raise 7 (S₊∙ 2)
  abstract
    agrees : (B : Pointed₀) (n : ℕ) (x : typ (Ω B)) → power n x ≡ H.iterate B n x
    agrees B zero x = refl
    agrees B (suc n) x = cong (x ∙_) (agrees B n x)

    extension : (F : Family) → Extend (fst (marked F))
    extension F = T.∣ A.Evaluate.extend (lowered F) , eq ∣₁
      where
      eq : (z : CP.HP 1) → A.Evaluate.extend (lowered F) (A.above 4 z) ≡ fst (marked F) (fst line z)
      eq z = A.Evaluate.bottom (lowered F) z
        ∙ cong (fst (A.Evaluate.first (lowered F)))
          (sym (line-chart z) ∙ sym (retEq (congSuspEquiv circle) (fst CP.line-suspension z)))

    obtain : (F : Family) → Extend (H.times (abs (R.val (marked F))) ∘ fst u)
    obtain F = T.map (λ { (v , q) → v , λ z → q z ∙ I.U.value n u (fst line z)
        ∙ agrees L.B n (fst u (fst line z)) })
      (lower-seven (fst (I.U.mul n u)) (I.scale u (marked F) (extension F)))
      where
      n : ℕ
      n = abs (R.val (marked F))

Reject : Type₀
Reject = (n : ℕ) → Extend (H.times n ∘ fst u) → n mod 5 ≡ 0

abstract
  obstruction : Reject → (F : Family) (n : ℕ) (g : S₊ 15 → S₊ 15) →
    ((x : S₊ 15) → F (pt (CP.HP∙ 4)) (invEq R.circle-chart x) ≡ power n (toSusp R.S (g x))) →
    (n · abs (degree 15 g)) mod 5 ≡ 0
  obstruction r F n g h = subst (λ k → k mod 5 ≡ 0)
    (cong abs (R.result (F (pt (CP.HP∙ 4))) n g h) ∙ abs· (pos n) (degree 15 g))
    (r (abs (R.val (marked F))) (obtain F))
