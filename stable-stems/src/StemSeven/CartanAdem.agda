{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.CartanAdem where

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_)
open import StemSeven.CartanPairing using (product)

private
  module CartanNormalize where
    -- At the prime three the coefficient eight is minus one.
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Path using (compPathl-cancel)
    open import Cubical.Foundations.GroupoidLaws using (rUnit)
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import StemSeven.CartanMixed using (K; Lifted; lifts)
    open import StemSeven.CubeGenerator using (X)
    open import StemSeven.PowerCoefficients using (T₁₃; module D₁₂)
    open import StemSeven.OddPlane using (period)
    open import StemSeven.ReducedPower using (ThreeLaw)
    open import StemSeven.PowerOdd using (left)
    import StemSeven.CartanLive as Live

    private
      module Sign (T : Pointed₀) (ep : (p : typ (Ω T)) → p ∙ (p ∙ p) ≡ refl) where
        d : typ (Ω T) → typ (Ω T)
        d p = p ∙ p

        abstract
          two : (p : typ (Ω T)) → d p ≡ sym p
          two p = sym (compPathl-cancel (sym p) (d p)) ∙ cong (sym p ∙_) (ep p)
            ∙ sym (rUnit (sym p))

          eight : (p : typ (Ω T)) → d (d (d p)) ≡ sym p
          eight p = two (d (d p)) ∙ cong sym (two (d p) ∙ cong sym (two p))

    module On (h : ThreeLaw) where
      open Live.On h using (module P; module M; module Q)
      abstract
        negative : (a : X → K) → PT.∥ ((x y : X) →
          P.right (a x ⌣ₖ a y) ≡ sym (left (a x ⌣ₖ a y))) ∥₁
        negative a = PT.map2 (λ r u x y →
            cong P.ψ (r (a x) (a y)) ∙ M.eight (a x) (a y) (u x) (u y)
            ∙ Sign.eight T₁₃ period (M.v (a x) (a y))
            ∙ cong sym (cong (fst D₁₂.op) (sym (product (a x) (a y))))) Q.formula (lifts a)

-- Only the negative branch of the primary relation can hold.
-- Classification of odd operations promotes the mixed test to the
-- whole Eilenberg–Mac Lane space.
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sum.Base using (inl; inr)
import Cubical.Data.Empty as E
import Cubical.HITs.SetTruncation as ST
open import StemSeven.ReducedPower using (ThreeLaw; additive₃)
open import StemSeven.OddPlane using (Low; trivial)
open import StemSeven.CubeGenerator using (X; c)
open import StemSeven.CartanMixed using (K)
open import StemSeven.PowerCoefficients using (module D₁₂)
open import StemSeven.PowerOdd using (left; left-sign)
open import StemSeven.JamesAdemCube using (cube)
open import StemSeven.TwelfthCoefficient using (agreement; comparison)
import StemSeven.CartanLive as L

import StemSeven.CubeProduct as C
import StemSeven.SecondPower as S
import StemSeven.OddPair as A

private
  absurd : ((x : coHomK 4) → left x ≡ refl) → E.⊥
  absurd z = ST.elim {B = λ u → u ≡ c → E.⊥}
    (λ _ → isProp→isSet (isPropΠ λ _ → E.isProp⊥))
    (λ a u → C.nonzero a u (λ x y → cong (fst D₁₂.op) (sym (product (a x) (a y)))
      ∙ z (a x ⌣ₖ a y))) c refl

module On (h : ThreeLaw) where
  open L.On h using (module P; live)
  module B = A.For left P.right
  Relation = (x : coHomK 4) → left x ≡ sym (P.right x)
  private
    abstract
      conflict : ((x : coHomK 4) → left x ≡ P.right x) → E.⊥
      conflict p = ST.elim {B = λ z → z ≡ c → E.⊥}
        (λ _ → isProp→isSet (isPropΠ λ _ → E.isProp⊥))
        (λ a u → PT.rec E.isProp⊥ (λ r → L.On.product h a u (λ x y →
          trivial (P.right (a x ⌣ₖ a y)) (r x y ∙ cong sym (p (a x ⌣ₖ a y)))))
          (CartanNormalize.On.negative h a)) c refl

      force : B.P.Multiple → Relation
      force (inl z) = E.rec (absurd z)
      force (inr (inl p)) = E.rec (conflict p)
      force (inr (inr p)) = p

  abstract
    negative : Low → PT.∥ Relation ∥₁
    negative low = PT.map force (B.multiple low left-sign P.right-sign live)

    original : Low → PT.∥ S.On.Negative h ∥₁
    original low = PT.map (λ p x → sym (agreement (cube x))
      ∙ cong (invEq comparison) (p x ∙ sym (P.reverse (P.φ x)))) (negative low)

abstract
  identity : Low → S.Test
  identity low = S.uniform (λ h → PT.map inr (On.original h low))
