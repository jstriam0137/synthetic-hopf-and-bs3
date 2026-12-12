{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.LoopPower where

-- The first three divided powers on ΩS⁵.  The linear and quadratic
-- coordinates extend uniquely from J₂, the cubic coordinate from J₃.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
import Cubical.HITs.Pushout as P
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.ZCohomology.Base
import Cubical.ZCohomology.Properties
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import StemSeven.JamesAdemCube using (cube; plus-case; double)
open import StemSeven.JamesAdemPair using (module Extend)
open import StemSeven.JamesAdemSquare using (pair-square)
open import StemSeven.JamesAdemOperation using (Half)
open import StemSeven.JamesModThree using (module Twelve)
import StemSeven.JamesReading as J
import StemSeven.JamesFinite as F
import StemSeven.JamesFiniteNull as N
import StemSeven.JamesCupFormula as CF
import StemSeven.JamesProduct as T
import StemSeven.JamesMixedCup as M
import StemSeven.JamesQuadratic as Q

L = typ (Ω (S₊∙ 5))
private
  i = fst F.read-three
  j = fst J.read-word
  A = typ F.three

  module Degree (Y : Type₀) (t : isOfHLevel 14 Y) (v : A → Y) where
    private
      iso = elim.isIsoPrecompose i 14 (λ _ → Y , t)
        (isConnectedFunSubtr 14 2 i F.read-three-connected)
    on-loops : L → Y
    on-loops = Iso.inv iso v
    abstract
      restrict : (a : A) → on-loops (i a) ≡ v a
      restrict = funExt⁻ (Iso.sec iso v)
      stage : (a : typ J.stage) → on-loops (j a) ≡ v (fst N.include a)
      stage a = cong on-loops (sym (cong (λ f → fst f a) N.read-agrees))
        ∙ restrict (fst N.include a)

  module D₁ = Degree (coHomK 4) (isOfHLevelPlus 8 (Tr.isOfHLevelTrunc 6))
    (λ w → T.linear (T.as-words w))
  module D₂ = Degree (coHomK 8) (isOfHLevelPlus 4 (Tr.isOfHLevelTrunc 10))
    (λ w → T.quadratic (T.as-words w))
  module D₃ = Degree (coHomK 12) (Tr.isOfHLevelTrunc 14)
    (λ w → T.cubic (T.as-words w))

open D₁ public renaming (on-loops to linear; stage to linear-stage) using ()
open D₂ public renaming (on-loops to quadratic; stage to quadratic-stage) using ()
open D₃ public renaming (on-loops to cubic) using ()

HalfLaw = (w : L) → Half (linear w) (quadratic w)
MixedLaw = (w : L) → linear w ⌣ₖ quadratic w ≡ Twelve.three (cubic w)
CubeLaw = (w : L) → cube (linear w) ≡ double (Twelve.three (cubic w))

private
  module HalfExt = Extend Half
    (λ _ _ → isConnectedSubtr 6 2 (isConnectedPath 8
      (Cubical.ZCohomology.Properties.isConnectedKn 7) _ _)) pair-square

abstract
  half : PT.∥ HalfLaw ∥₁
  half = PT.map (λ p → Iso.inv (elim.isIsoPrecompose j 9
    (λ w → Half (linear w) (quadratic w) , isOfHLevelPath' 9 (Tr.isOfHLevelTrunc 10) _ _)
    (isConnectedFunSubtr 9 3 j J.M.read-connected))
    (λ a → transport (sym (cong₂ Half (linear-stage a) (quadratic-stage a))) (p a))) HalfExt.section

  mixed : PT.∥ MixedLaw ∥₁
  mixed = PT.map (λ p → Iso.inv (elim.isIsoPrecompose i 13
    (λ w → (linear w ⌣ₖ quadratic w ≡ Twelve.three (cubic w)) ,
      isOfHLevelPath' 13 (Tr.isOfHLevelTrunc 14) _ _)
    (isConnectedFunSubtr 13 3 i F.read-three-connected))
    (λ a → cong₂ _⌣ₖ_ (D₁.restrict a) (D₂.restrict a) ∙ funExt⁻ p a
      ∙ cong Twelve.three (sym (D₃.restrict a)))) (Iso.fun ST.PathIdTrunc₀Iso CF.stage-cup)

  cube-is-six : PT.∥ CubeLaw ∥₁
  cube-is-six = PT.map2 (λ h m w → sym (plus-case (linear w) (quadratic w) (h w))
    ∙ cong double (m w)) half mixed

  reduced : PT.∥ ((w : L) → Twelve.ρ (cube (linear w)) ≡ Twelve.ρ (0ₖ 12)) ∥₁
  reduced = PT.map (λ p w → cong Twelve.ρ
    (p w ∙ sym (interchange (cubic w))) ∙ zero (double (cubic w))) cube-is-six
    where
    swap : (a b c d : coHomK 12) →
      (a +ₖ b) +ₖ (c +ₖ d) ≡ (a +ₖ c) +ₖ (b +ₖ d)
    swap a b c d = sym (assocₖ 12 a b _) ∙ cong (a +ₖ_)
      (assocₖ 12 b c d ∙ cong (_+ₖ d) (commₖ 12 b c) ∙ sym (assocₖ 12 c b d)) ∙ assocₖ 12 a c _
    interchange : (x : coHomK 12) → Twelve.three (double x) ≡ double (Twelve.three x)
    interchange x = cong (double x +ₖ_) (swap x x x x) ∙ swap x x (double x) (double x)
    zero : (x : coHomK 12) → Twelve.ρ (Twelve.three x) ≡ Twelve.ρ (0ₖ 12)
    zero x = cong Tr.∣_∣ₕ (sym (seam x) ∙ seam (0ₖ 12))
      ∙ cong Twelve.ρ (cong (0ₖ 12 +ₖ_) (rUnitₖ 12 (0ₖ 12)) ∙ rUnitₖ 12 (0ₖ 12))
      where
      seam : (a : coHomK 12) → Path Twelve.C (P.inl tt) (P.inr (Twelve.three a))
      seam = P.push
