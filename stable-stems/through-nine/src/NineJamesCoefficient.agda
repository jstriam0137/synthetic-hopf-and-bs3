{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineJamesCoefficient where

-- Pullback of L₃ along the James–Hopf map. Compute over ℤ first.
-- In H¹²(ΩS³) the factors two and three can be cancelled separately.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Int using (ℤ; pos; abs; ·lCancel)
open import Cubical.Data.Nat using (ℕ; suc; zero; _·_; isSetℕ; snotz; module PlusBis)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom; compGroupIso; invGroupIso)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws using (assoc-⌣; -ₕDistₗ)
open import StemSeven.ProjectiveExtension using (L)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.WordCoordinates using (D₁; D₄; D₅; encode; tenth)
open import StemSeven.MiddleCoordinates using (D₂)
open import StemSeven.JamesPowers using (mul; right; left; square; fifth)
open import NineJamesPowers using (sextic; sixth)
import StemSeven.WordDerivative as Deriv
import StemSeven.RimRunClasses as James
import StemSeven.LoopPower as Five
import JamesCoefficients as C
import Cubical.Cohomology.EilenbergMacLane.Base as H
import ChangeCoefficients as Change

D₆ : coHom 12 L
D₆ = ST.∣ sextic ∘ fst encode ∣₂

private
  G = coHomGr 12 L
  coordinate = compGroupIso (invGroupIso (coHomIso 12 (equivToIso encode)))
    (compGroupIso (Deriv.On.shift 10)
      (compGroupIso (coHomIso 10 (equivToIso encode)) (fst tenth)))
  read = GroupIso→GroupHom coordinate

  abstract
    cancel : (k : ℕ) (u v : fst G) → mul (suc k) u ≡ mul (suc k) v → u ≡ v
    cancel k u v p = isoFunInjective (fst coordinate) u v
      (·lCancel n (fst read u) (fst read v)
        (ℤ·≡· n (fst read u) ∙ sym (homPresℤ· read u n)
        ∙ cong (fst read) p ∙ homPresℤ· read v n
        ∙ sym (ℤ·≡· n (fst read v))) (λ q → snotz (cong abs q)))
      where
      n : ℤ
      n = pos (suc k)

    reassociate : D₁ ⌣ (D₁ ⌣ D₄) ≡ (D₁ ⌣ D₁) ⌣ D₄
    reassociate = assoc-⌣ 2 2 8 D₁ D₁ D₄
      ∙ cong (λ p → subst (λ k → coHom k L) p ((D₁ ⌣ D₁) ⌣ D₄))
        (isSetℕ _ _ (sym (PlusBis.+'-assoc 2 2 8)) refl) ∙ transportRefl _

abstract
  product : D₂ ⌣ D₄ ≡ mul 15 D₆
  product = cancel 1 (D₂ ⌣ D₄) (mul 15 D₆)
    (sym (left 4 8 2 D₂ D₄) ∙ cong (_⌣ D₄) (sym (square (fst encode)))
      ∙ sym reassociate ∙ cong (D₁ ⌣_) (fifth (fst encode))
      ∙ right 2 10 5 D₁ D₅ ∙ cong (mul 5) (sixth (fst encode))
      ∙ sym (multiply G D₆ 5 6) ∙ multiply G D₆ 2 15)

module On (h : James.U →∙ James.V) (p : James.Agreement h) where
  private module M = C.On h p
  open M using (a; b)

  c : coHom 12 L
  c = ST.∣ Five.cubic ∘ fst h ∣₂

  private
    abstract
      mixed : a ⌣ b ≡ mul 3 c
      mixed = Iso.inv ST.PathIdTrunc₀Iso
        (PT.map (λ t → funExt (t ∘ fst h)) Five.mixed)
        ∙ cong (λ y → c +ₕ (c +ₕ y)) (sym (rUnitₕ 12 c))

      normalized : c ≡ a ⌣ D₄
      normalized = cancel 2 c (a ⌣ D₄) (sym mixed ∙ cong (a ⌣_) M.eight ∙ right 4 8 3 a D₄)

  abstract
    twelve : (c ≡ mul 15 D₆) ⊎ (c ≡ -ₕ (mul 15 D₆))
    twelve = sign M.four
      where
      sign : (a ≡ D₂) ⊎ (a ≡ -ₕ D₂) → (c ≡ mul 15 D₆) ⊎ (c ≡ -ₕ (mul 15 D₆))
      sign (inl r) = inl (normalized ∙ cong (_⌣ D₄) r ∙ product)
      sign (inr r) = inr (normalized ∙ cong (_⌣ D₄) r ∙ sym (-ₕDistₗ 4 8 D₂ D₄) ∙ cong -ₕ_ product)

  module Coefficients (A : AbGroup ℓ-zero) (two : (x : fst A) →
    pos 2 ℤ[ AbGroup→Group A ]· x ≡ GroupStr.1g (snd (AbGroup→Group A))) where
    private
      K = AbGroup→Group (H.coHomGr 12 A L)
      module B = GroupStr (snd K)
      kill = Change.On.ModTwo.double A 11 two L
      map : (coHomK-ptd 12 →∙ EM∙ A 12) → GroupHom G K
      map f = Change.On.Map.induced A 11 f L

      odd : (k : ℕ) (x : fst K) → pos (suc (k · 2)) ℤ[ K ]· x ≡ x
      odd zero x = B.·IdR x
      odd (suc k) x = cong (x B.·_) (cong (x B.·_) (odd k x) ∙ kill x) ∙ B.·IdR x

    abstract
      degree-twelve : (f : coHomK-ptd 12 →∙ EM∙ A 12) → fst (map f) c ≡ fst (map f) D₆
      degree-twelve f = signed twelve ∙ homPresℤ· (map f) D₆ (pos 15) ∙ odd 7 _
        where
        v : coHom 12 L
        v = mul 15 D₆
        signed : (c ≡ v) ⊎ (c ≡ -ₕ v) → fst (map f) c ≡ fst (map f) v
        signed (inl e) = cong (fst (map f)) e
        signed (inr e) = cong (fst (map f)) e ∙ IsGroupHom.presinv (snd (map f)) v
          ∙ sym (GroupTheory.invUniqueR K {g = fst (map f) v} {h = fst (map f) v} (kill (fst (map f) v)))
