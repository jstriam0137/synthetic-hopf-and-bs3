{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BetaSeven where

-- The marked three-primary element has a unique Toda representative
-- already on S⁷. The fifth suspension introduces a minus sign.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq; secEq)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (suspFun∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'-comm; π'∘∙Hom; π'Gr; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective; GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Range using (module Stem)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import UnstableClient using (thirteen-seven)
open import MarkedSixth using (sixth-stem)
open import SuspendedClasses using (normalize)
open import HigherStems.HopfPrimary using (module Three; module Seven)
open import TenthSuspensions using (A; E₈; E₉; E₁₀; E₁₁)
open import BetaOne as B using (α₁)
open import OddTenth using (stable; module Odd)
import OctonionicSquare
import TenthMarks as M
import MarkedNullHopf
import StemSeven.TorsionTransfer
import HigherStems.Toda as Toda
import TodaSuspension as Suspension
import TodaTorsion

module Bracket = Toda.Bracket (α₁ 2) (α₁ 5) (α₁ 8)
open Bracket public using (Member; Candidate)
private
  module K = TodaTorsion.For (α₁ 2) (α₁ 5) (α₁ 8)
  module Bound = K.Shift (isConnectedSubtr 3 5 (sphereConnected 7)) 3 (B.three 8)
  module G = GroupStr (snd (A 7))
  module H = GroupStr (snd (A 12))
  open IsGroupHom

  abstract
    cancel : {X Y : Group₀} (f : GroupHom X Y) (x : fst X) →
      pos 3 ℤ[ X ]· x ≡ GroupStr.1g (snd X) →
      ((y : fst Y) → pos 2 ℤ[ Y ]· y ≡ GroupStr.1g (snd Y)) →
      fst f x ≡ GroupStr.1g (snd Y)
    cancel {X} {Y} f x p two =
      sym (GroupStr.·IdR (snd Y) (fst f x))
      ∙ cong (GroupStr._·_ (snd Y) (fst f x)) (sym (two (fst f x)))
      ∙ sym (homPresℤ· f x (pos 3)) ∙ cong (fst f) p ∙ pres1 (snd f)

    step : (k : ℕ) → ∣ suspFun∙ (fst (α₁ k)) ∣₂ ≡ ∣ α₁ (suc k) ∣₂
    step k = cong ∣_∣₂ (normalize (Three.index k) (α₁ k)) ∙ B.step k

    onto : isSurjective K.suspension
    onto y = T.∣ invEq (fst (Seven.step 0)) y , secEq (fst (Seven.step 0)) y ∣₁

  module S₂ = Suspension.Between (α₁ 2) (α₁ 5) (α₁ 8)
  module S₃ = Suspension.Between (α₁ 3) (α₁ 6) (α₁ 9)
  module S₄ = Suspension.Between (α₁ 4) (α₁ 7) (α₁ 10)
  module S₅ = Suspension.Between (α₁ 5) (α₁ 8) (α₁ 11)
  module S₆ = Suspension.Between (α₁ 6) (α₁ 9) (α₁ 12)

  abstract
    even : {X Y : Group₀} (f : GroupHom X Y) (x : fst X) →
      GroupStr.inv (snd Y) (fst f (GroupStr.inv (snd X) x)) ≡ fst f x
    even {X} {Y} f x = cong (GroupStr.inv (snd Y)) (presinv (snd f) x)
      ∙ GroupTheory.invInv Y (fst f x)

    raise₂ : (x : fst (A 7)) → Member x →
      Toda.Bracket.Member (α₁ 4) (α₁ 7) (α₁ 10)
        (fst OctonionicSquare.Tenth.double x)
    raise₂ x p = subst (Toda.Bracket.Member (α₁ 4) (α₁ 7) (α₁ 10))
      (even E₈ _) (S₃.member-at (α₁ 4) (α₁ 7) (α₁ 10) (step 3) (step 6) (step 9) _
        (S₂.member-at (α₁ 3) (α₁ 6) (α₁ 9) (step 2) (step 5) (step 8) x p))

    raise₄ : (x : fst (A 7)) → Member x →
      Toda.Bracket.Member (α₁ 6) (α₁ 9) (α₁ 12)
        (fst E₁₀ (fst E₉ (fst OctonionicSquare.Tenth.double x)))
    raise₄ x p = subst (Toda.Bracket.Member (α₁ 6) (α₁ 9) (α₁ 12))
      (even E₁₀ _) (S₅.member-at (α₁ 6) (α₁ 9) (α₁ 12) (step 5) (step 8) (step 11) _
        (S₄.member-at (α₁ 5) (α₁ 8) (α₁ 11) (step 4) (step 7) (step 10) _ (raise₂ x p)))

abstract
  exists : T.∥ Candidate ∥₁
  exists = Bracket.from-null-classes
    (cancel (π'∘∙Hom 12 (α₁ 2)) ∣ α₁ 5 ∣₂ (B.three 5)
      (Chart.period 1 (π'Gr 12 (S₊∙ 7)) thirteen-seven))
    (cancel (π'∘∙Hom 15 (α₁ 5)) ∣ α₁ 8 ∣₂ (B.three 8)
      (Chart.period 1 (π'Gr 15 (S₊∙ 10)) (sixth-stem 2)))

  nine : (x : fst (A 7)) → Member x → pos 9 ℤ[ A 7 ]· x ≡ G.1g
  nine = Bound.bound onto 3 (B.three 2)

  image : (x : fst (A 7)) → Member x → M.β₁ ≡ H.inv (fst stable x)
  image x p = cong fst (isContr→isProp M.singleton MarkedNullHopf.Beta.β₁ (_ ,
    S₆.member-at (α₁ 7) (α₁ 10) (α₁ 13) (step 6) (step 9) (step 12) _ (raise₄ x p)))

private
  scale = StemSeven.TorsionTransfer.Torsion.scale (A 12) (π'-comm 20 {A = S₊∙ 12}) 3
  module Nine = Odd 4
  module E = Nine.Map

  abstract
    stable-value : (x : fst (A 7)) → Member x → fst stable x ≡ H.inv M.β₁
    stable-value x p = sym (GroupTheory.invInv (A 12) (fst stable x))
      ∙ cong H.inv (sym (image x p))

    unique : isProp Candidate
    unique (x , p) (y , q) = Σ≡Prop (λ _ → T.squash₁) (cong fst path)
      where
      e : fst E.X.group ≃ fst E.Y.group
      e = fst Nine.equivalence
      u : fst E.X.group
      u = x , nine x p
      v : fst E.X.group
      v = y , nine y q
      path : u ≡ v
      path = sym (retEq e u) ∙ cong (invEq e)
        (kerGroup≡ E.Y.scale {x = fst e u} {y = fst e v}
          (stable-value x p ∙ sym (stable-value y q))) ∙ retEq e v

mark : Candidate
mark = T.rec unique (λ x → x) exists

β₁ : fst (A 7)
β₁ = fst mark

abstract
  singleton : isContr Candidate
  singleton = mark , unique mark

  sign : fst stable β₁ ≡ H.inv M.β₁
  sign = stable-value β₁ (snd mark)

  three : pos 3 ℤ[ A 7 ]· β₁ ≡ G.1g
  three = Nine.reflect _ small (homPresℤ· stable β₁ (pos 3)
    ∙ cong (pos 3 ℤ[ A 12 ]·_) sign
    ∙ presinv (snd scale) M.β₁ ∙ cong H.inv M.three ∙ GroupTheory.inv1g (A 12))
    where
    small : pos 9 ℤ[ A 7 ]· (pos 3 ℤ[ A 7 ]· β₁) ≡ G.1g
    small = sym (multiply (A 7) β₁ 9 3) ∙ multiply (A 7) β₁ 3 9
      ∙ cong (pos 3 ℤ[ A 7 ]·_) (nine _ (snd mark)) ∙ rUnitℤ· (A 7) (pos 3)

  criterion : (β₁ ≡ G.1g) ≡ (M.β₁ ≡ H.1g)
  criterion = hPropExt (G.is-set _ _) (H.is-set _ _)
    (λ p → image _ (snd mark) ∙ cong H.inv (cong (fst stable) p ∙ pres1 (snd stable))
      ∙ GroupTheory.inv1g (A 12))
    (λ p → Nine.reflect _ (nine _ (snd mark)) (sign ∙ cong H.inv p ∙ GroupTheory.inv1g (A 12)))
