{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module CyclicInvolutionAction where

-- A map from Cₙ × C₂ × L whose values are involutions is determined
-- by the first axis if it kills the second and doubling on L is onto.
-- No choice of a half in L is needed.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; idGroupEquiv; compGroupHom)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (Period)
import CyclicInvolutionImage
open IsGroupHom

C = ℤGroup/_
Model : ℕ → Group₀ → Group₀
Model n L = DirProd (DirProd (C n) (C 2)) L

module At (n : ℕ) (L : Group₀)
  (halves : (v : fst L) → T.∥ Σ[ u ∈ fst L ] GroupStr._·_ (snd L) u u ≡ v ∥₁) where
  G = C (suc n)
  Whole = Model (suc n) L
  private
    module A = GroupStr (snd G)
    module V = GroupStr (snd L)
    module U = GroupStr (snd (C 2))
    module P = Chart n G idGroupEquiv

  axis : GroupHom G Whole
  fst axis x = (x , U.1g) , V.1g
  snd axis = makeIsGroupHom λ x y → ≡-× (≡-× refl refl) (sym (V.·IdR _))

  tail : GroupHom L Whole
  fst tail v = (A.1g , U.1g) , v
  snd tail = makeIsGroupHom λ x y → ≡-× (≡-× (sym (A.·IdR _)) refl) refl

  mark : fst Whole
  mark = (A.1g , (1 , tt)) , V.1g

  long : fst Whole
  long = fst axis P.generator

  module For {Y : Group₀} (f : GroupHom Whole Y) (bit : (x : fst Whole) → Period 2 Y (fst f x))
    (off : isInKer f mark) where
    private
      module B = GroupStr (snd Y)
      t = compGroupHom tail f

    a = compGroupHom axis f

    abstract
      ignore : (v : fst L) → isInKer t v
      ignore v = T.rec (B.is-set _ _) (λ { (u , e) → cong (fst t) (sym e) ∙ pres· (snd t) u u
        ∙ cong (fst t u B.·_) (sym (B.·IdR _)) ∙ bit (fst tail u) }) (halves v)

      split : (x : fst G) (b : fst (C 2)) (v : fst L) → fst f ((x , b) , v) ≡ fst a x
      split x b v = cong (fst f) (≡-× (≡-× (sym (A.·IdR x)) (sym (U.·IdL b))) (sym (V.·IdL v)))
        ∙ pres· (snd f) (fst axis x) ((A.1g , b) , v)
        ∙ cong (fst a x B.·_) (rest b) ∙ B.·IdR _
        where
        rest : (i : fst (C 2)) → isInKer f ((A.1g , i) , v)
        rest = ℤ/2-elim (ignore v) (cong (fst f)
          (≡-× (≡-× (sym (A.·IdR _)) refl) (sym (V.·IdL v)))
          ∙ pres· (snd f) mark (fst tail v) ∙ cong₂ B._·_ off (ignore v) ∙ B.·IdR _)

      evaluate : (p : fst Whole) → fst f p ≡ pos (fst (fst (fst p))) ℤ[ Y ]· fst f long
      evaluate ((x , b) , v) = split x b v ∙ cong (fst a) (sym (P.generates x))
        ∙ homPresℤ· a P.generator (pos (fst x))

    private
      module I = CyclicInvolutionImage.Along n T.∣ idGroupEquiv ∣₁ a
        (λ x → cong (fst a x B.·_) (sym (B.·IdR _)) ∙ bit (fst axis x))

    abstract
      identify : (y : fst Y) → ¬ (y ≡ B.1g) → isInIm f y → fst f long ≡ y
      identify y live = T.rec (B.is-set _ _) λ { (((x , b) , v) , h) →
        let p = sym (split x b v) ∙ h in
        sym (I.generator idGroupEquiv x (λ q → live (sym p ∙ q))) ∙ p }
