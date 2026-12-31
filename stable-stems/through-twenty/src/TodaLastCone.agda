{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TodaLastCone where

-- An unstable zero test for a triple Toda bracket. Fix a nullhomotopy
-- of gh. It extends g over the cone of h. We may choose a compatible
-- nullhomotopy of fg precisely when f kills that extension.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; cong-∙; lCancel)
open import Cubical.Foundations.Path using (compPath→Square; Square→compPath; compPathl-cancel)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.Pushout as P
open import Cubical.HITs.Susp using (north; south; merid)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; nullhomotopy-at-basepoint)
import HigherStems.Toda as Toda
import HigherStems.TodaNullVariation as Variation
import TripleConeFactor

module For {A B C D : Pointed₀} (f : C →∙ D) (g : B →∙ C) (h : A →∙ B) where
  module K = Toda.Bracket f g h
  module M = PointedArrow h
  extend = M.specified-extension g

  module At (q : K.RightNull) where
    u = f ∘∙ extend q
    private
      module L = Variation.Adjunct A D
      Q : (a : typ A) → fst f (fst g (fst h a)) ≡ fst f (pt C)
      Q a i = fst f (fst (q i) a)

    module Given (p : K.LeftNull) where
      private
        module X = TripleConeFactor.For f g h p q
        R : (b : typ B) → fst f (fst g b) ≡ pt D
        R b i = fst (p i) b

        contract : ((a : typ A) → K.loop p q a ≡ refl) → u ≡ const∙ _ _
        contract e = constantPointed≡ u (funExt H)
          where
          face : (a : typ A) → Square (Q a) refl (R (fst h a)) (snd f)
          face a = compPath→Square (cong (R (fst h a) ∙_) (sym (e a))
            ∙ compPathl-cancel (R (fst h a)) (Q a ∙ snd f))
          H : (v : typ M.Cofiber) → fst u v ≡ pt D
          H (P.inl tt) = snd f
          H (P.inr b) = R b
          H (P.push a i) j = face a j (~ i)

        law : (a : typ A) → (λ i → fst ((sym X.left ∙ X.right) i) a) ≡ K.loop p q a
        law a = cong-∙ ev (sym X.left) X.right
          ∙ cong₂ _∙_ (cong sym (cong-∙ ev (cong (_∘∙ h) p) pre ∙ sym (rUnit _)))
            (cong-∙ ev (∘∙-assoc f g h) (cong (f ∘∙_) q ∙ post) ∙ sym (lUnit _)
             ∙ cong-∙ ev (cong (f ∘∙_) q) post)
          where
          ev : (A →∙ D) → typ D
          ev z = fst z a
          pre : const∙ B D ∘∙ h ≡ const∙ A D
          pre = ΣPathP (refl , sym (rUnit refl))
          post : f ∘∙ const∙ A C ≡ const∙ A D
          post = snd (post∘∙ A f)

      abstract
        vanishes : K.value (p , q) ≡ ∣ const∙ _ _ ∣₂ → ∣ u ∣₂ ≡ ∣ const∙ _ _ ∣₂
        vanishes z = T.rec (ST.squash₂ _ _) (λ t → cong ∣_∣₂ (contract λ a →
          sym (law a) ∙ (λ j i → fst (t j i) a)))
          (L.null-loop (sym X.left ∙ X.right) (cong ∣_∣₂ X.read ∙ z))

    module Back (r : u ≡ const∙ _ _) where
      private
        j = M.quotient
        restrict : u ∘∙ j ≡ f ∘∙ g
        restrict = ∘∙-assoc f (extend q) j ∙ cong (f ∘∙_) (M.specified-extension-codomain g q)
        finish : const∙ M.Cofiber D ∘∙ j ≡ const∙ B D
        finish = ΣPathP (refl , sym (rUnit refl))

      p : K.LeftNull
      p = sym restrict ∙ cong (_∘∙ j) r ∙ finish

      private
        R : (v : typ M.Cofiber) → fst u v ≡ pt D
        R v i = fst (r i) v
        read : (b : typ B) → (λ i → fst (p i) b) ≡ R (P.inr b)
        read b = cong-∙ ev (sym restrict) (cong (_∘∙ j) r ∙ finish)
          ∙ cong₂ _∙_ (cong sym (cong-∙ ev (∘∙-assoc f (extend q) j)
              (cong (f ∘∙_) (M.specified-extension-codomain g q)) ∙ sym (lUnit refl)))
            (cong-∙ ev (cong (_∘∙ j) r) finish ∙ sym (rUnit _))
          ∙ sym (lUnit _)
          where ev : (B →∙ D) → typ D
                ev v = fst v b

        law : (a : typ A) → K.loop p q a ≡ refl
        law a = cong₂ _∙_ (cong sym (read (fst h a)))
          (cong (Q a ∙_) (sym (nullhomotopy-at-basepoint u r ∙ sym (lUnit (snd f))))
            ∙ sym (Square→compPath (λ i j → R (P.push a (~ j)) i)) ∙ sym (rUnit _))
          ∙ lCancel _

      abstract
        zero : K.value (p , q) ≡ ∣ const∙ _ _ ∣₂
        zero = cong ∣_∣₂ (constantPointed≡ _ (funExt λ
          { north → refl ; south → refl ; (merid a i) j → law a j i }))

  Killed = T.∥ Σ[ q ∈ K.RightNull ] ∣ At.u q ∣₂ ≡ ∣ const∙ _ _ ∣₂ ∥₁
  abstract
    criterion : K.Member ∣ const∙ _ _ ∣₂ ≡ Killed
    criterion = hPropExt T.squash₁ T.squash₁
      (T.map λ { ((p , q) , z) → q , At.Given.vanishes q p z })
      (T.rec T.squash₁ λ { (q , t) → T.map
        (λ r → (At.Back.p q r , q) , At.Back.zero q r) (Iso.fun ST.PathIdTrunc₀Iso t) })
