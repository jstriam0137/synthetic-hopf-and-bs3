{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CircleInversion where

-- An involution of ΩS³ fixes all even divided powers.  Its multiplier
-- on the first generator occurs twice in each consecutive pair.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Nat using (ℕ; suc; snotz; module PlusBis)
open import Cubical.Data.Int using (ℤ; pos; injPos; ·lCancel)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupIso; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupIso; invGroupIso; GroupIso→GroupHom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·)
open import Cubical.Algebra.AbGroup.Properties using (multₗHom)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws
open import StemSeven.ProjectiveExtension using (L)
open import StemSeven.MooreJamesCell using (R)
open import StemSeven.MooreJamesGysin using (module Bundle)
open import StemSeven.WordCoordinates
open import StemSeven.MiddleCoordinates using (D₂; D₃; degree-four; degree-six)
open import StemSeven.JamesPowers using (mul; square; third; fourth; fifth; W)
open import NineJamesPowers using (sixth)
open import NineJamesCoefficient using (D₆)
open import CircleWordOrder using (twelve)
import StemSeven.WordDerivative as D
open PlusBis

private
  abstract
    cancel : (n k : ℕ) {b : coHom n L} → Integral n b → (x y : coHom n L) →
      mul (suc k) x ≡ mul (suc k) y → x ≡ y
    cancel n k (e , _) x y p = isoFunInjective (fst e) x y
      (·lCancel (pos (suc k)) _ _ (step x ∙ cong (Iso.fun (fst e)) p ∙ sym (step y)) (λ e → snotz (injPos e)))
      where
      step : (a : coHom n L) → pos (suc k) Cubical.Data.Int.· Iso.fun (fst e) a
        ≡ Iso.fun (fst e) (mul (suc k) a)
      step a = ℤ·≡· _ _ ∙ sym (homPresℤ· (GroupIso→GroupHom e) a (pos (suc k)))

module Involution (t : L → L) (inv : (u : L) → t (t u) ≡ u) where
  private
    j = fst (generated 2 D₁ bottom (coHomFun 2 t D₁))
    act : (n : ℕ) → coHom n L → coHom n L
    act n = j ℤ[ coHomGr n L ]·_
    T₁ = coHomFun 2 t D₁

    abstract
      first : T₁ ≡ act 2 D₁
      first = snd (generated 2 D₁ bottom T₁)

      undo : act 2 T₁ ≡ D₁
      undo = sym (homPresℤ· (coHomMorph 2 t) D₁ j)
        ∙ cong (coHomFun 2 t) (sym first)
        ∙ cong ST.∣_∣₂ (funExt λ x → cong (JamesThreeLetterProduct.linear ∘ fst encode) (inv x))
        where
        import JamesThreeLetterProduct

      pull : (n : ℕ) (a : coHom n L) →
        coHomFun (2 +' n) t (D₁ ⌣ a) ≡ T₁ ⌣ coHomFun n t a
      pull n = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl

    module Step (n k : ℕ) (a : coHom n L) (b : coHom (2 +' n) L)
      (i : Integral (2 +' n) b) (p : D₁ ⌣ a ≡ mul (suc k) b) where
      m = 2 +' n
      right : GroupHom (coHomGr 2 L) (coHomGr m L)
      right = (_⌣ a) , makeIsGroupHom (λ x y → rightDistr-⌣ 2 n x y a)
      left : GroupHom (coHomGr n L) (coHomGr m L)
      left = (T₁ ⌣_) , makeIsGroupHom (leftDistr-⌣ 2 n T₁)
      abstract
        start : mul (suc k) (coHomFun m t b) ≡ T₁ ⌣ coHomFun n t a
        start = sym (homPresℤ· (coHomMorph m t) b (pos (suc k)))
          ∙ cong (coHomFun m t) (sym p) ∙ pull n a

        even : coHomFun n t a ≡ act n a → coHomFun m t b ≡ b
        even e = cancel m k i _ _ (start ∙ cong (T₁ ⌣_) e ∙ homPresℤ· left a j
          ∙ sym (homPresℤ· right T₁ j) ∙ cong (_⌣ a) undo ∙ p)

        odd : coHomFun n t a ≡ a → coHomFun m t b ≡ act m b
        odd e = cancel m k i _ _ (start ∙ cong₂ _⌣_ first e ∙ homPresℤ· right D₁ j
          ∙ cong (act m) p ∙ homPresℤ· (multₗHom (coHomGroup m L) j) b (pos (suc k)))

    module Two = Step 2 1 D₁ D₂ degree-four (square (fst encode))
    module Three = Step 4 2 D₂ D₃ degree-six (third (fst encode))
    module Four = Step 6 3 D₃ D₄ eighth (fourth (fst encode))
    module Five = Step 8 4 D₄ D₅ tenth (fifth (fst encode))
    module Six = Step 10 5 D₅ D₆ twelve (sixth (fst encode))

  abstract
    fixed : (x : coHom 12 L) → coHomFun 12 t x ≡ x
    fixed x = let (u , e) = generated 12 D₆ twelve x in
      cong (coHomFun 12 t) e ∙ homPresℤ· (coHomMorph 12 t) D₆ u
      ∙ cong (u ℤ[ coHomGr 12 L ]·_) (Six.even (Five.odd (Four.even (Three.odd (Two.even first)))))
      ∙ sym e

private
  pull : (n : ℕ) → GroupIso (coHomGr n W) (coHomGr n L)
  pull n = coHomIso n (equivToIso encode)
  shift = compGroupIso (invGroupIso (pull 11)) (compGroupIso (D.On.shift 9) (pull 9))
  abstract
    eleven : (x : coHom 11 L) → x ≡ 0ₕ 11
    eleven x = sym (Iso.ret (fst shift) x)
      ∙ cong (Iso.inv (fst shift)) (ninth _) ∙ IsGroupHom.pres1 (snd (invGroupIso shift))

module Flip = Involution sym (λ _ → refl)

abstract
  same : {X : Type₀} (f g : X → R) → ((x : X) → fst (g x) ≡ sym (fst (f x))) →
    (x : coHom 12 R) → coHomFun 12 g x ≡ coHomFun 12 f x
  same {X} f g p x = T.rec (ST.squash₂ _ _) (λ { (y , q) →
    cong (coHomFun 12 g) (sym q) ∙ compare y
      ∙ cong (coHomFun 12 (fst ∘ f)) (Flip.fixed y) ∙ finish y ∙ cong (coHomFun 12 f) q })
    (Bundle.KerSusp∘ϕ⊂Im-p 10 x (eleven _))
    where
    compare : (y : coHom 12 L) → coHomFun 12 g (fst (Bundle.p-hom 12) y)
      ≡ coHomFun 12 (fst ∘ f) (coHomFun 12 sym y)
    compare = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong ST.∣_∣₂ (funExt λ x → cong u (p x))
    finish : (y : coHom 12 L) → coHomFun 12 (fst ∘ f) y ≡ coHomFun 12 f (fst (Bundle.p-hom 12) y)
    finish = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl
