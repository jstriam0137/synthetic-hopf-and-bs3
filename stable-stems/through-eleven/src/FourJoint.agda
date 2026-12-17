{-# OPTIONS --safe --cubical --guardedness #-}
module FourJoint where

private
  module JointImage where
    -- For two observations f and g on A, an upper bound on the pair
    -- can be divided by the number of g-values witnessed on ker f.
    open import Cubical.Foundations.Prelude
    open import Cubical.Data.Nat using (ℕ; suc; _·_)
    open import Cubical.Data.Fin.Base using (Fin)
    open import Cubical.Data.Sigma using (Σ≡Prop; ≡-×)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer; isSurjective)
    open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
    open import Cubical.Algebra.Group.Subgroup using (imGroup)
    open import Cubical.Algebra.Group.DirProd using (DirProd)
    open import StemThree.FiniteFamilyBound using (Bound; ImageBound; image-via; image-surjection)
    open import StemThree.GroupImageBound using (kernel-read; extension)
    open import FiniteStem using (module Cancel)
    open IsGroupHom

    module Joint {A B C : Group₀} (f : GroupHom A B) (g : GroupHom A C) where
      pair : GroupHom A (DirProd B C)
      fst pair x = fst f x , fst g x
      snd pair = makeIsGroupHom λ x y → ≡-× (pres· (snd f) x y) (pres· (snd g) x y)
      P = imGroup pair
      F = imGroup f
      mu : fst A → fst P
      mu x = fst pair x , T.∣ x , refl ∣₁

      private
        eqP : {x y : fst P} → fst x ≡ fst y → x ≡ y
        eqP = Σ≡Prop (λ _ → T.squash₁)
        eqF : {x y : fst F} → fst x ≡ fst y → x ≡ y
        eqF = Σ≡Prop (λ _ → T.squash₁)
        proj : GroupHom P F
        fst proj (a , p) = fst a , T.map (λ { (v , t) → v , cong fst t }) p
        snd proj = makeIsGroupHom λ x y → eqF refl
        abstract
          onto : isSurjective proj
          onto (a , r) = T.map (λ { (v , t) → mu v , eqF t }) r

          short : {n : ℕ} → ImageBound n (kernel-read f g) → ImageBound n (kernel-read pair g)
          short h l x = T.map (λ { (a , r) → a , λ i j t →
            ≡-× (r i j t) (snd (x i) ∙ sym (snd (x j))) }) (h l x)

      abstract
        size : {m n : ℕ} → ImageBound m (fst g) → ImageBound n (kernel-read f g) →
          Bound (m · n) (fst P)
        size {m} {n} a b = image-surjection {m = m · n} mu (λ { (x , r) → T.map (λ { (v , t) → v , eqP t }) r })
          (λ l x → T.map (λ { (t , p) → t , λ i j s → eqP (p i j s) })
            (extension pair g {m} {n} a (short {n} b) l x))

        divide : (k d : ℕ) (w : Fin (suc d) → fst A) →
          ((b e : Fin (suc d)) → fst g (w b) ≡ fst g (w e) → b ≡ e) →
          ((b : Fin (suc d)) → isInKer f (w b)) →
          Bound (k · suc d) (fst P) → ImageBound k (fst f)
        divide k d w distinct killed bound = image-via {m = k} (fst f) (λ (x : fst F) → fst x)
          (λ x → T.∣ (fst f x , T.∣ x , refl ∣₁) , refl ∣₁)
          (λ l x → T.map (λ { (t , p) → t , λ i j s → cong fst (p i j s) })
            (Cancel.cancel k d proj onto (λ b → mu (w b))
              (λ b e r → distinct b e (cong (λ u → snd (fst u)) r))
              (λ b → eqF (killed b)) bound l x))

-- Independent binary values on the kernel occupy four places
-- in every fibre of the projection of the joint image.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StemThree.FiniteFamilyBound using (ImageBound)
open import StemThree.GroupImageBound using (kernel-read)
open JointImage using (module Joint)
open IsGroupHom

module On {A B C : Group₀} (f : GroupHom A B) (g : GroupHom A C)
  (u v : fst A) (ku : isInKer f u) (kv : isInKer f v)
  (nz : ¬ (isInKer g u)) (ny : ¬ (isInKer g v)) (diff : ¬ (fst g v ≡ fst g u))
  (two : GroupStr._·_ (snd C) (fst g u) (fst g u) ≡ GroupStr.1g (snd C)) where
  private
    module A = GroupStr (snd A)
    module B = GroupStr (snd B)
    module C = GroupStr (snd C)
    module J = Joint f g
    x = fst g u
    y = fst g v

    w : Fin 4 → fst A
    w (0 , _) = A.1g
    w (1 , _) = u
    w (2 , _) = v
    w (3 , _) = u A.· v
    w (suc (suc (suc (suc _))) , ())

    z : Fin 4 → fst C
    z (0 , _) = C.1g
    z (1 , _) = x
    z (2 , _) = y
    z (3 , _) = x C.· y
    z (suc (suc (suc (suc _))) , ())

    abstract
      value : (i : Fin 4) → fst g (w i) ≡ z i
      value (0 , _) = pres1 (snd g)
      value (1 , _) = refl
      value (2 , _) = refl
      value (3 , _) = pres· (snd g) u v
      value (suc (suc (suc (suc _))) , ())

      killed : (i : Fin 4) → isInKer f (w i)
      killed (0 , _) = pres1 (snd f)
      killed (1 , _) = ku
      killed (2 , _) = kv
      killed (3 , _) = pres· (snd f) u v ∙ cong₂ B._·_ ku kv ∙ B.·IdR _
      killed (suc (suc (suc (suc _))) , ())

      d0 : ¬ (x C.· y ≡ C.1g)
      d0 t = diff (GroupTheory.·CancelL C x (t ∙ sym two))
      d1 : ¬ (x C.· y ≡ x)
      d1 t = ny (GroupTheory.·CancelL C x (t ∙ sym (C.·IdR x)))
      d2 : ¬ (x C.· y ≡ y)
      d2 t = nz (GroupTheory.·CancelR C y (t ∙ sym (C.·IdL y)))

      distinct : (i j : Fin 4) → z i ≡ z j → i ≡ j
      distinct (0 , _) (0 , _) t = refl
      distinct (0 , _) (1 , _) t = Empty.rec (nz (sym t))
      distinct (0 , _) (2 , _) t = Empty.rec (ny (sym t))
      distinct (0 , _) (3 , _) t = Empty.rec (d0 (sym t))
      distinct (1 , _) (0 , _) t = Empty.rec (nz t)
      distinct (1 , _) (1 , _) t = refl
      distinct (1 , _) (2 , _) t = Empty.rec (diff (sym t))
      distinct (1 , _) (3 , _) t = Empty.rec (d1 (sym t))
      distinct (2 , _) (0 , _) t = Empty.rec (ny t)
      distinct (2 , _) (1 , _) t = Empty.rec (diff t)
      distinct (2 , _) (2 , _) t = refl
      distinct (2 , _) (3 , _) t = Empty.rec (d2 (sym t))
      distinct (3 , _) (0 , _) t = Empty.rec (d0 t)
      distinct (3 , _) (1 , _) t = Empty.rec (d1 t)
      distinct (3 , _) (2 , _) t = Empty.rec (d2 t)
      distinct (3 , _) (3 , _) t = refl
      distinct (suc (suc (suc (suc _))) , ()) _
      distinct _ (suc (suc (suc (suc _))) , ())

  abstract
    bound : ImageBound 8 (fst g) → ImageBound 2 (kernel-read f g) → ImageBound 4 (fst f)
    bound a b = J.divide 4 3 w
      (λ i j t → distinct i j (sym (value i) ∙ t ∙ value j)) killed (J.size {8} {2} a b)
