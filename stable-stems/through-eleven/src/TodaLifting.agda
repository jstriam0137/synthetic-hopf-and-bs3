{-# OPTIONS --safe --cubical --guardedness #-}
module TodaLifting where

-- Transfer a Toda value through a diagram of four pointed spaces.
-- Only two of its vertical maps need a path-lifting hypothesis.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPathl-cancel; compPathr-cancel)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (ΣPathP; _×_)
open import Cubical.HITs.Susp using (Susp; north; south; merid)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
  using (isConnectedFun; isConnectedCong; isConnectedSuc→isSurjection)
import HigherStems.Toda as Toda
import HigherStems.TodaNaturality as Natural
import HigherStems.TodaNullVariation as Variation
import TodaSlide

-- The second inclusion ⟨f,g,sv⟩ ⊆ ⟨f,gs,v⟩.
module Right {K L B C D : Pointed₀}
  (f : C →∙ D) (g : B →∙ C) (s : L →∙ B) (v : K →∙ L) where
  module Source = Toda.Bracket f g (s ∘∙ v)
  module Target = Toda.Bracket f (g ∘∙ s) v

  left-null : Source.LeftNull → Target.LeftNull
  left-null p = sym (∘∙-assoc f g s) ∙ cong (_∘∙ s) p
    ∙ ΣPathP (refl , sym (rUnit refl))

  right-null : Source.RightNull → Target.RightNull
  right-null q = ∘∙-assoc g s v ∙ q

  private
    module With (p : Source.LeftNull) (q : Source.RightNull) (x : typ K) where
      y = fst v x
      P₀ : fst f (fst g (fst s y)) ≡ pt D
      P₀ i = fst (p i) (fst s y)
      Q₀ : fst g (fst s y) ≡ pt C
      Q₀ i = fst (q i) x

      first : (λ i → fst (left-null p i) y) ≡ P₀
      first = cong-∙ (λ m → fst m y) (sym (∘∙-assoc f g s))
          (cong (_∘∙ s) p ∙ ΣPathP (refl , sym (rUnit refl)))
        ∙ cong (refl ∙_) (cong-∙ (λ m → fst m y) (cong (_∘∙ s) p)
          (ΣPathP (refl , sym (rUnit refl))))
        ∙ sym (lUnit (P₀ ∙ refl)) ∙ sym (rUnit P₀)

      second : (λ i → fst (right-null q i) x) ≡ Q₀
      second = cong-∙ (λ m → fst m x) (∘∙-assoc g s v) q ∙ sym (lUnit Q₀)

      loops : Target.loop (left-null p) (right-null q) x ≡ Source.loop p q x
      loops = cong₂ (λ u w → sym u ∙ cong (fst f) w ∙ snd f) first second

  abstract
    representative : (p : Source.LeftNull) (q : Source.RightNull) →
      Target.representative (left-null p) (right-null q) ≡ Source.representative p q
    representative p q = ΣPathP (funExt compare , refl)
      where
      compare : (x : Susp (typ K)) →
        fst (Target.representative (left-null p) (right-null q)) x ≡
          fst (Source.representative p q) x
      compare north = refl
      compare south = refl
      compare (merid x i) j = With.loops p q x j i

    member : (x : Source.Classes) → Source.Member x → Target.Member x
    member x = T.map λ { ((p , q) , e) →
      (left-null p , right-null q) , cong ∣_∣₂ (representative p q) ∙ e }

-- A connected map on mapping spaces lifts a specified nullhomotopy,
-- including the correction from composition of pointed maps.
LiftsNull : (K : Pointed₀) {B C : Pointed₀} → (B →∙ C) → Type₀
LiftsNull K {B} {C} t = (a : K →∙ B) (p : t ∘∙ a ≡ const∙ K C) →
  T.∥ Σ[ q ∈ a ≡ const∙ K B ] (cong (t ∘∙_) q ∙ snd (post∘∙ K t) ≡ p) ∥₁

abstract
  connected : (K : Pointed₀) {B C : Pointed₀} (t : B →∙ C) →
    isConnectedFun 2 (fst (post∘∙ K t)) → LiftsNull K t
  connected K {B} t conn a p = T.map (λ { (q , path) →
    q , cong (_∙ snd (post∘∙ K t)) path ∙ compPathr-cancel (snd (post∘∙ K t)) p })
    (isConnectedSuc→isSurjection (isConnectedCong 1 (t ∘∙_) conn {a} {const∙ K B})
      (p ∙ sym (snd (post∘∙ K t))))

module Composite {K L M C : Pointed₀} (t : M →∙ C) (w : L →∙ M) (v : K →∙ L) where
  null : (w ∘∙ v ≡ const∙ K M) → (t ∘∙ w) ∘∙ v ≡ const∙ K C
  null q = ∘∙-assoc t w v ∙ cong (t ∘∙_) q ∙ snd (post∘∙ K t)

  abstract
    lift-null : LiftsNull K t → (p : (t ∘∙ w) ∘∙ v ≡ const∙ K C) →
      T.∥ Σ[ q ∈ w ∘∙ v ≡ const∙ K M ] null q ≡ p ∥₁
    lift-null lifting p = T.map (λ { (q , e) → q ,
      cong (∘∙-assoc t w v ∙_) e ∙ compPathl-cancel (∘∙-assoc t w v) p })
      (lifting (w ∘∙ v) (sym (∘∙-assoc t w v) ∙ p))

-- A lift on the right makes the inclusion of TodaSlide reversible.
module Back {K L M C D : Pointed₀}
  (f : C →∙ D) (t : M →∙ C) (w : L →∙ M) (v : K →∙ L) where
  module S = TodaSlide.Left f t w v
  module P = Composite t w v

  abstract
    member : LiftsNull K t → (x : S.Target.Classes) → S.Target.Member x → S.Source.Member x
    member lifting x = T.rec T.squash₁ λ { ((p , q) , path) →
      let r = ∘∙-assoc f t w ∙ p in
      T.map (λ { (s , e) → (r , s) ,
        sym (cong ∣_∣₂ (S.representative r s))
          ∙ cong₂ (λ a b → S.Target.value (a , b))
            (compPathl-cancel (sym (∘∙-assoc f t w)) p) e ∙ path })
        (P.lift-null lifting q) }

-- A lift on the left pulls a bracket member back along postcomposition.
module Post {K L M N D : Pointed₀}
  (u : N →∙ D) (z : M →∙ N) (w : L →∙ M) (v : K →∙ L) where
  module S = Natural.Post u z w v
  module P = Composite u z w

  Image : S.Target.Classes → Type₀
  Image x = T.∥ Σ[ y ∈ S.Source.Classes ] (S.Source.Member y × (x ≡ S.class-map y)) ∥₁

  abstract
    member : LiftsNull L u → (x : S.Target.Classes) → S.Target.Member x → Image x
    member lifting x = T.rec T.squash₁ λ { ((p , q) , path) →
      T.map (λ { (r , e) → S.Source.value (r , q) , snd (S.Source.from-choices (r , q)) ,
        sym path ∙ cong (λ a → S.Target.value (a , q)) (sym e) ∙ sym (S.value-natural (r , q)) })
        (P.lift-null lifting p) }

-- K ─v→ L ─w→ M ─z→ N
-- ║     ↓s    ↓t    ↓u
-- K ─h→ B ─g→ C ─f→ D
-- Commutation is required only in homotopy classes.
module Diagram {K L M N B C D : Pointed₀}
  (f : C →∙ D) (g : B →∙ C) (h : K →∙ B)
  (z : M →∙ N) (w : L →∙ M) (v : K →∙ L)
  (s : L →∙ B) (t : M →∙ C) (u : N →∙ D) where

  module Below = Toda.Bracket f g h
  module Above = Toda.Bracket z w v
  private
    module A = Natural.SameRightClass f g h (s ∘∙ v)
    module B₁ = Right f g s v
    module B₂ = Back f t w v
    module C₁ = Variation.SameLeftClass (f ∘∙ t) (u ∘∙ z) w v
    module C₂ = Post u z w v

    abstract
      replace-middle : ∣ g ∘∙ s ∣₂ ≡ ∣ t ∘∙ w ∣₂ → (x : Below.Classes) →
        B₁.Target.Member x → B₂.S.Target.Member x
      replace-middle eq x m = T.rec T.squash₁
        (λ path → subst (λ a → Toda.Bracket.Member f a v x) path m)
        (Iso.fun ST.PathIdTrunc₀Iso eq)

  abstract
    transfer : ∣ h ∣₂ ≡ ∣ s ∘∙ v ∣₂ → ∣ g ∘∙ s ∣₂ ≡ ∣ t ∘∙ w ∣₂ →
      ∣ f ∘∙ t ∣₂ ≡ ∣ u ∘∙ z ∣₂ → LiftsNull K t → LiftsNull L u →
      (x : Below.Classes) → Below.Member x →
      T.∥ Σ[ y ∈ Above.Classes ] (Above.Member y × (x ≡ ST.map (u ∘∙_) y)) ∥₁
    transfer a b c t-lifts u-lifts x m =
      C₂.member u-lifts x (C₁.member c x (B₂.member t-lifts x
        (replace-middle b x (B₁.member x (A.member a x m)))))
