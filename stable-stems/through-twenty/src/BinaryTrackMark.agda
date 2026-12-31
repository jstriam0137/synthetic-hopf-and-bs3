{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BinaryTrackMark where

-- A marking assigns bits to paths. Concatenation and addition are
-- controlled by a prescribed difference function. Both proofs and
-- marked functions can therefore be built from mere representatives.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import EMTrackTest using (module F)

Mark : {X : Type} → (X → X → Bool) → Type
Mark {X} r = Σ[ f ∈ (X → Bool) ] T.∥ X ∥₁ × ((x y : X) → f x ≡ r x y F.+ f y)

abstract
  level : {X : Type} (r : X → X → Bool) → isSet (Mark r)
  level r = isSetΣ (isSetΠ λ _ → F.is-set) (λ f →
    isProp→isSet (isProp× T.squash₁ (isPropΠ2 λ _ _ → F.is-set _ _)))

  exchange : (a b c d : Bool) → (a F.+ b) F.+ (c F.+ d) ≡ (a F.+ c) F.+ (b F.+ d)
  exchange a b c d = sym (F.+Assoc a b _) ∙ cong (a F.+_) (F.+Assoc b c d
    ∙ cong (F._+ d) (F.+Comm b c) ∙ sym (F.+Assoc c b d)) ∙ F.+Assoc a c _

module On {X : Type} (r : X → X → Bool)
    (sum : (x y z : X) → r x z ≡ r x y F.+ r y z) where
  fixed : X → Mark r
  fixed x = (λ y → r y x) , T.∣ x ∣₁ , λ u v → sum u v x

  module Along {I : Type} (t : T.∥ I ∥₁) (f : I → X) (g : I → Bool)
      (e : (i j : I) → g i ≡ r (f i) (f j) F.+ g j) where
    private
      score : X → I → Bool
      score x i = r x (f i) F.+ g i
      abstract
        same : (x : X) (i j : I) → score x i ≡ score x j
        same x i j = cong (r x (f i) F.+_) (e i j) ∙ F.+Assoc _ _ _
          ∙ cong (F._+ g j) (sym (sum x (f i) (f j)))
    value : X → Bool
    value x = T.rec→Set F.is-set (score x) (same x) t
    abstract
      reads : (x : X) (i : I) → value x ≡ r x (f i) F.+ g i
      reads x i = cong (T.rec→Set F.is-set (score x) (same x)) (T.squash₁ t T.∣ i ∣₁)

      changes : (x y : X) → value x ≡ r x y F.+ value y
      changes x y = T.rec (F.is-set _ _) (λ i → reads x i
        ∙ cong (F._+ g i) (sum x y (f i)) ∙ sym (F.+Assoc _ _ _)
        ∙ cong (r x y F.+_) (sym (reads y i))) t
    mark : Mark r
    mark = value , T.map f t , changes

  project : {I : Type} {s : I → I → Bool} (m : Mark s) (f : I → X) →
    ((i j : I) → r (f i) (f j) ≡ s i j) → Mark r
  project m f e = Along.mark (fst (snd m)) f (fst m)
    (λ i j → snd (snd m) i j ∙ cong (F._+ fst m j) (sym (e i j)))

  both : {I J : Type} {s : I → I → Bool} {v : J → J → Bool}
    (m : Mark s) (n : Mark v) (f : I → J → X) →
    ((i i′ : I) (j j′ : J) → r (f i j) (f i′ j′) ≡ s i i′ F.+ v j j′) → Mark r
  both {I} {J} m n f e = Along.mark {I = I × J} (T.map2 _,_ (fst (snd m)) (fst (snd n)))
    (λ t → f (fst t) (snd t)) (λ t → fst m (fst t) F.+ fst n (snd t))
    (λ { (i , j) (i′ , j′) → cong₂ F._+_ (snd (snd m) i i′) (snd (snd n) j j′)
      ∙ exchange _ _ _ _ ∙ cong (F._+ (fst m i′ F.+ fst n j′)) (sym (e i i′ j j′)) })
