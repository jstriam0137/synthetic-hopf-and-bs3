{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HigherStems.TodaNaturality where

-- Pre- and postcomposition of the actual Toda map, with transported
-- defining nullhomotopies.  These give membership transport, not equality
-- of all values of the two potentially different multivalued brackets.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPath→Square; compPathl-cancel)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Susp using (Susp; north; south; merid; suspFun; suspFun∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import HigherStems.Toda as Toda

private
  const-pre : {A B C : Pointed₀} (k : A →∙ B) →
    const∙ B C ∘∙ k ≡ const∙ A C
  const-pre k = ΣPathP (refl , sym (rUnit refl))

  -- Change the basepoint of a loop while retaining all paths in its
  -- defining word.  No commutativity of the path groupoid is used.
  post-square : {X : Type₀} {x y z w : X}
    (p : x ≡ y) (q : x ≡ z) (v : z ≡ y) (t : y ≡ w) →
    Square (sym p ∙ q ∙ v) (sym (p ∙ t) ∙ q ∙ v ∙ t) t t
  post-square p q v t = compPath→Square
    (cong (λ s → t ∙ s ∙ q ∙ v ∙ t) (symDistr p t)
      ∙ cong (t ∙_) (sym (assoc (sym t) (sym p) (q ∙ v ∙ t)))
      ∙ compPathl-cancel t (sym p ∙ q ∙ v ∙ t)
      ∙ cong (sym p ∙_) (assoc q v t)
      ∙ assoc (sym p) (q ∙ v) t)

module Pre {W A B C D : Pointed₀}
  (f : C →∙ D) (g : B →∙ C) (h : A →∙ B) (k : W →∙ A) where

  module Source = Toda.Bracket f g h
  module Target = Toda.Bracket f g (h ∘∙ k)

  -- Explicit associativity and constant-map witnesses transport q.
  right-null : Source.RightNull → Target.RightNull
  right-null q = sym (∘∙-assoc g h k)
    ∙ cong (_∘∙ k) q ∙ const-pre k

  choices : Source.Choices → Target.Choices
  choices (p , q) = p , right-null q

  private
    right-null-at : (q : Source.RightNull) (w : typ W) →
      (λ i → right-null q i .fst w) ≡ (λ i → q i .fst (k .fst w))
    right-null-at q w =
      cong-∙ (λ m → m .fst w) (sym (∘∙-assoc g h k))
        (cong (_∘∙ k) q ∙ const-pre k)
      ∙ cong (refl ∙_)
        (cong-∙ (λ m → m .fst w) (cong (_∘∙ k) q) (const-pre k))
      ∙ sym (lUnit ((λ i → q i .fst (k .fst w)) ∙ refl))
      ∙ sym (rUnit (λ i → q i .fst (k .fst w)))

    loop-natural : (p : Source.LeftNull) (q : Source.RightNull) (w : typ W) →
      Source.loop p q (k .fst w) ≡ Target.loop p (right-null q) w
    loop-natural p q w = cong
      (λ a → sym (λ i → p i .fst (h .fst (k .fst w)))
        ∙ cong (f .fst) a ∙ f .snd)
      (sym (right-null-at q w))

    homotopy : (p : Source.LeftNull) (q : Source.RightNull) (x : Susp (typ W)) →
      Source.representative p q .fst (suspFun (k .fst) x)
        ≡ Target.representative p (right-null q) .fst x
    homotopy p q north = refl
    homotopy p q south = refl
    homotopy p q (merid w i) j = loop-natural p q w j i

  representative-natural : (p : Source.LeftNull) (q : Source.RightNull) →
    Source.representative p q ∘∙ suspFun∙ (k .fst)
      ≡ Target.representative p (right-null q)
  representative-natural p q = ΣPathP
    (funExt (homotopy p q) , sym (rUnit refl))

  class-map : Source.Classes → Target.Classes
  class-map = ST.map (_∘∙ suspFun∙ (k .fst))

  value-natural : (c : Source.Choices) → class-map (Source.value c) ≡ Target.value (choices c)
  value-natural (p , q) = cong ST.∣_∣₂ (representative-natural p q)

  member : (x : Source.Classes) → Source.Member x → Target.Member (class-map x)
  member x = PT.map λ { (c , path) →
    choices c , sym (value-natural c) ∙ cong class-map path }

  candidate : Source.Candidate → Target.Candidate
  candidate (x , m) = class-map x , member x m

-- Replacing the right-hand map transports its actual nullhomotopy.
-- The filler makes the representative equality explicit, including the
-- transported pointed-map coherence, rather than choosing a new witness.
module ReplaceRight {A B C D : Pointed₀}
  (f : C →∙ D) (g : B →∙ C) {h h' : A →∙ B} (path : h ≡ h') where

  module Source = Toda.Bracket f g h
  module Target = Toda.Bracket f g h'

  right-null : Source.RightNull → Target.RightNull
  right-null q = subst (λ u → g ∘∙ u ≡ const∙ A C) path q

  choices : Source.Choices → Target.Choices
  choices (p , q) = p , right-null q

  representative-natural : (p : Source.LeftNull) (q : Source.RightNull) →
    Source.representative p q ≡ Target.representative p (right-null q)
  representative-natural p q i = Toda.Bracket.representative f g (path i) p
    (subst-filler (λ u → g ∘∙ u ≡ const∙ A C) path q i)

  value-natural : (c : Source.Choices) → Source.value c ≡ Target.value (choices c)
  value-natural (p , q) = cong ST.∣_∣₂ (representative-natural p q)

  member : (x : Source.Classes) → Source.Member x → Target.Member x
  member x = PT.map λ { (c , e) → choices c , sym (value-natural c) ∙ e }

  candidate : Source.Candidate → Target.Candidate
  candidate (x , m) = x , member x m

-- Class equality gives only a mere path of right-hand maps.  Membership
-- is a proposition, so it still transports without choosing that path.
module SameRightClass {A B C D : Pointed₀}
  (f : C →∙ D) (g : B →∙ C) (h h' : A →∙ B) where

  module Source = Toda.Bracket f g h
  module Target = Toda.Bracket f g h'

  member : ST.∣ h ∣₂ ≡ ST.∣ h' ∣₂ →
    (x : Source.Classes) → Source.Member x → Target.Member x
  member path x m = PT.rec PT.squash₁
    (λ p → ReplaceRight.member f g p x m) (Iso.fun ST.PathIdTrunc₀Iso path)

  candidate : ST.∣ h ∣₂ ≡ ST.∣ h' ∣₂ → Source.Candidate → Target.Candidate
  candidate path (x , m) = x , member path x m

module Post {A B C D E : Pointed₀}
  (a : D →∙ E) (f : C →∙ D) (g : B →∙ C) (h : A →∙ B) where

  module Source = Toda.Bracket f g h
  module Target = Toda.Bracket (a ∘∙ f) g h

  -- The final path moves a(pt D) to pt E, rather than dropping a's
  -- pointed-map witness when composing the original nullhomotopy.
  left-null : Source.LeftNull → Target.LeftNull
  left-null p = ∘∙-assoc a f g
    ∙ cong (a ∘∙_) p ∙ post∘∙ B a .snd

  choices : Source.Choices → Target.Choices
  choices (p , q) = left-null p , q

  private
    left-null-at : (p : Source.LeftNull) (b : typ B) →
      (λ i → left-null p i .fst b)
        ≡ cong (a .fst) (λ i → p i .fst b) ∙ a .snd
    left-null-at p b =
      cong-∙ (λ m → m .fst b) (∘∙-assoc a f g)
        (cong (a ∘∙_) p ∙ post∘∙ B a .snd)
      ∙ cong (refl ∙_)
        (cong-∙ (λ m → m .fst b) (cong (a ∘∙_) p) (post∘∙ B a .snd))
      ∙ sym (lUnit (cong (a .fst) (λ i → p i .fst b) ∙ a .snd))

    module With (p : Source.LeftNull) (q : Source.RightNull) (x : typ A) where
      P = cong (a .fst) (λ i → p i .fst (h .fst x))
      Q = cong (λ c → a .fst (f .fst c)) (λ i → q i .fst x)
      F = cong (a .fst) (f .snd)

      source-loop : cong (a .fst) (Source.loop p q x) ≡ sym P ∙ Q ∙ F
      source-loop = cong-∙ (a .fst) (sym (λ i → p i .fst (h .fst x)))
          (cong (f .fst) (λ i → q i .fst x) ∙ f .snd)
        ∙ cong (sym P ∙_)
          (cong-∙ (a .fst) (cong (f .fst) (λ i → q i .fst x)) (f .snd))

      target-loop : Target.loop (left-null p) q x
        ≡ sym (P ∙ a .snd) ∙ Q ∙ F ∙ a .snd
      target-loop = cong (λ t → sym t ∙ Q ∙ F ∙ a .snd)
        (left-null-at p (h .fst x))

      square : Square (cong (a .fst) (Source.loop p q x))
        (Target.loop (left-null p) q x) (a .snd) (a .snd)
      square = subst (λ u → Square u (Target.loop (left-null p) q x) (a .snd) (a .snd))
        (sym source-loop)
        (subst (λ v → Square (sym P ∙ Q ∙ F) v (a .snd) (a .snd))
          (sym target-loop) (post-square P Q F (a .snd)))

    homotopy : (p : Source.LeftNull) (q : Source.RightNull) (x : Susp (typ A)) →
      a .fst (Source.representative p q .fst x)
        ≡ Target.representative (left-null p) q .fst x
    homotopy p q north = a .snd
    homotopy p q south = a .snd
    homotopy p q (merid x i) j = With.square p q x j i

  representative-natural : (p : Source.LeftNull) (q : Source.RightNull) →
    a ∘∙ Source.representative p q ≡ Target.representative (left-null p) q
  representative-natural p q = ΣPathP
    (funExt (homotopy p q) ,
      (sym (lUnit (a .snd)) ◁ λ i j → a .snd (i ∨ j)))

  class-map : Source.Classes → Target.Classes
  class-map = ST.map (a ∘∙_)

  value-natural : (c : Source.Choices) → class-map (Source.value c) ≡ Target.value (choices c)
  value-natural (p , q) = cong ST.∣_∣₂ (representative-natural p q)

  member : (x : Source.Classes) → Source.Member x → Target.Member (class-map x)
  member x = PT.map λ { (c , path) →
    choices c , sym (value-natural c) ∙ cong class-map path }

  candidate : Source.Candidate → Target.Candidate
  candidate (x , m) = class-map x , member x m
