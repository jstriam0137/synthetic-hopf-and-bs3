{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ExactAccounting where

-- An exact sequence of two adjacent homotopy groups gives a
-- multiplicative inequality. Carry the lower-degree factors as
-- finite indices, cancelling them only after the entire tower.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
import Cubical.HITs.PropositionalTruncation as T

private module RefineLabels where
  -- Refine labels using local lifts over each occupied label. The
  -- fibres may be translated differently at different representatives.
  open import Cubical.Data.Nat using (ℕ; zero; suc; _·_)
  open import Cubical.Data.Fin.Base using (Fin; any?; fzero)
  open import Cubical.Data.Fin.Properties using (discreteFin)
  open import Cubical.Relation.Nullary using (yes; no)
  import Cubical.Data.Empty as Empty
  open import StemThree.FiniteFamilyBound using
    (ImageBound; Labels; finite-choice; pair-label; pair-label-injective)

  private
    module Representatives {l m : ℕ} (a : Fin (suc l) → Fin m) where
      r : Fin m → Fin (suc l)
      r x with any? (λ i → discreteFin (a i) x)
      ... | yes (i , _) = i
      ... | no _ = fzero

      occupied : (i : Fin (suc l)) → a (r (a i)) ≡ a i
      occupied i with any? (λ j → discreteFin (a j) (a i))
      ... | yes (j , p) = p
      ... | no h = Empty.rec (h (i , refl))

  abstract
    refine : {l m n : ℕ} {X Y Z : Type} (x : Fin l → X) (label : Fin l → Fin m)
      (read : Y → Z) (patch : Fin l → Z → X) →
      ((i j : Fin l) → label i ≡ label j → T.∥ Σ[ v ∈ Y ] patch j (read v) ≡ x i ∥₁) →
      ImageBound n read → T.∥ Labels (m · n) x ∥₁
    refine {zero} x label read patch local bound = T.∣ (λ ()) , (λ ()) ∣₁
    refine {suc l} {m} {n} {X} {Y} {Z} x label read patch local bound =
      T.rec T.squash₁ step (finite-choice λ i → local i (r (label i)) (sym (occupied i)))
      where
      open Representatives label
      step : ((i : Fin (suc l)) → Σ[ v ∈ Y ] patch (r (label i)) (read v) ≡ x i) →
        T.∥ Labels (m · n) x ∥₁
      step t = T.map join (bound (suc l) (fst ∘ t))
        where
        join : Labels n (read ∘ fst ∘ t) → Labels (m · n) x
        join (b , ctrl) = (λ i → pair-label (label i , b i)) , λ i j p →
          let h = pair-label-injective {a = label i , b i} {b = label j , b j} p in
          sym (snd (t i)) ∙ cong₂ patch (cong r (cong fst h)) (ctrl i j (cong snd h)) ∙ snd (t j)

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; ·-comm; ·-assoc; ·-identityʳ) renaming (_·_ to _*_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Data.Sigma using (_×_; ≡-×)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StemThree.FiniteFamilyBound using (ImageBound; Labels; Bound; finite-choice)
open import BinarySeparation using (Coordinates; Split)
open RefineLabels using (refine)
open IsGroupHom

tag : {A G : Group₀} (f : GroupHom A G) (w : ℕ) → fst A × Fin w → fst G × Fin w
tag f w (x , i) = fst f x , i

-- If B with w copies admits k labels, the image of f with w·d
-- copies admits k·c labels. The ratio c/d need not be integral.
Estimate : {A G : Group₀} (f : GroupHom A G) (B : Group₀) (c d : ℕ) → Type
Estimate f B c d = (k w : ℕ) → Bound k (fst B × Fin w) →
  ImageBound (k * c) (tag f (w * d))

Cosets : {X B : Group₀} (p : GroupHom X B) (d : ℕ) → Type
Cosets {X} {B} p d = Σ[ u ∈ (Fin d → fst B) ] ((x y : fst X) (i j : Fin d) →
  GroupStr._·_ (snd B) (fst p x) (u i) ≡ GroupStr._·_ (snd B) (fst p y) (u j) → i ≡ j)

abstract
  representatives : {X B D : Group₀} (p : GroupHom X B) (q : GroupHom B D) →
    ((x : fst X) → isInKer q (fst p x)) → isSurjective q →
    {d : ℕ} (a : Fin d → fst D) → ((i j : Fin d) → a i ≡ a j → i ≡ j) →
    T.∥ Cosets p d ∥₁
  representatives {X} {B} {D} p q zero onto {d} a mono = T.map proof
    (finite-choice (onto ∘ a))
    where
    module V = GroupStr (snd B)
    module W = GroupStr (snd D)
    proof : ((i : Fin d) → Σ[ u ∈ fst B ] fst q u ≡ a i) → Cosets p d
    proof t = fst ∘ t , λ x y i j h → mono i j
      (sym (at x i) ∙ cong (fst q) h ∙ at y j)
      where
      at : (x : fst X) (i : Fin d) → fst q (fst p x V.· fst (t i)) ≡ a i
      at x i = pres· (snd q) _ _ ∙ cong₂ W._·_ (zero x) (snd (t i)) ∙ W.·IdL _

  terminal : {A G : Group₀} (f : GroupHom A G) (B : Group₀) →
    ((x : fst A) → isInKer f x) → Estimate f B 1 1
  terminal {A} {G} f B killed k w b =
    subst2 (λ r s → ImageBound r (tag f s)) (sym (·-identityʳ k)) (sym (·-identityʳ w))
      λ l u → T.map (λ { (a , h) → a , λ i j p →
        ≡-× (killed _ ∙ sym (killed _)) (cong snd (h i j p)) })
        (b l (λ i → GroupStr.1g (snd B) , snd (u i)))

private
  module Difference {A X B : Group₀} (a : GroupHom X A) (b : GroupHom A B)
      (exact : (x : fst A) → isInKer b x → isInIm a x) where
    module U = GroupStr (snd A)
    module V = GroupStr (snd B)
    abstract
      translate : (x y : fst A) → fst b x ≡ fst b y →
        T.∥ Σ[ t ∈ fst X ] (fst a t U.· y) ≡ x ∥₁
      translate x y p = T.map (λ { (t , h) → t , cong (U._· y) h
        ∙ sym (U.·Assoc x (U.inv y) y) ∙ cong (x U.·_) (U.·InvL y) ∙ U.·IdR x })
        (exact (x U.· U.inv y) (pres· (snd b) x _
          ∙ cong₂ V._·_ p (presinv (snd b) y) ∙ V.·InvR _))

-- A′ → A → C → B′ → B. The last homomorphism has at least d
-- distinguished cosets. Only the two indicated kernel lifts and
-- one vanishing composite are needed.
module Step {A′ A C B′ B : Group₀}
    (i : GroupHom A′ A) (q : GroupHom A C)
    (δ : GroupHom C B′) (p : GroupHom B′ B)
    (top : (x : fst A) → isInKer q x → isInIm i x)
    (zero : (x : fst A) → isInKer δ (fst q x))
    (bottom : (x : fst B′) → isInKer p x → isInIm δ x) where
  private
    module V = GroupStr (snd B′)
    module W = GroupStr (snd B)
    module Up = Difference i q top
    module Down = Difference δ p bottom

    module Lower {d w k v : ℕ} (u : Cosets p d) (b : Bound k (fst B × Fin w))
        (small : ImageBound v (fst δ)) where
      private
        e : Iso (Fin w × Fin d) (Fin (w * d))
        e = Iso-Fin×Fin-Fin·
        Y = fst B′ × Fin (w * d)
        index = Iso.inv e ∘ snd {A = fst B′}
        name : Y → fst B × Fin w
        name y = (fst p (fst y) W.· fst u (snd (index y))) , fst (index y)

        adjust : (y : Y) → fst B′ → Y
        adjust y z = (z V.· fst y) , snd y

        exact : (y z : Y) → name y ≡ name z →
          T.∥ Σ[ t ∈ fst C ] adjust z (fst δ t) ≡ y ∥₁
        exact y z h = T.map (λ { (t , l) → t , ≡-× l (sym tags) })
          (Down.translate (fst y) (fst z) eq)
          where
          j = snd (index y)
          j′ = snd (index z)
          s : j ≡ j′
          s = snd u (fst y) (fst z) j j′ (cong fst h)
          tags : snd y ≡ snd z
          tags = sym (Iso.sec e _) ∙ cong (Iso.fun e) (≡-× (cong snd h) s) ∙ Iso.sec e _
          eq : fst p (fst y) ≡ fst p (fst z)
          eq = GroupTheory.·CancelR B (fst u j′)
            (cong (fst p (fst y) W.·_) (cong (fst u) (sym s)) ∙ cong fst h)

      abstract
        bound : Bound (k * v) Y
        bound l y = T.rec T.squash₁ (λ { (a , ctrl) →
          refine y a (fst δ) (adjust ∘ y) (λ r s h → exact (y r) (y s) (ctrl r s h)) small })
          (b l (name ∘ y))

    ordered : (k r v x : ℕ) → r * (k * v * x) ≡ k * (r * v * x)
    ordered k r v x = ·-assoc r (k * v) x
      ∙ cong (_* x) (·-assoc r k v ∙ cong (_* v) (·-comm r k) ∙ sym (·-assoc k r v))
      ∙ sym (·-assoc k (r * v) x)

  abstract
    combine : {G : Group₀} {c d a b : ℕ} (f : GroupHom A G) →
      Coordinates c C → T.∥ Cosets p d ∥₁ →
      Estimate (compGroupHom i f) B′ a b → Estimate f B (c * a) (d * b)
    combine {G} {c} {d} {a} {b} f rank marks next k w small =
      subst (λ r → ImageBound (k * (c * a)) (tag f r)) (sym (·-assoc w d b))
        (λ l x → T.rec T.squash₁ (λ u →
          upper u l x (rank δ (fst q ∘ fst ∘ x) (zero ∘ fst ∘ x))) marks)
      where
      module Z = GroupStr (snd G)
      high : GroupHom A′ G
      high = compGroupHom i f
      n : ℕ
      n = (w * d) * b
      upper : Cosets p d → (l : ℕ) (x : Fin l → fst A × Fin n) →
        Split c δ (fst q ∘ fst ∘ x) → T.∥ Labels (k * (c * a)) (tag f n ∘ x) ∥₁
      upper u l x (r , v , e , (label , ctrl) , rest) =
        subst (λ m → T.∥ Labels m (tag f n ∘ x) ∥₁)
          (ordered k r v a ∙ cong (λ j → k * (j * a)) e)
          (refine (tag f n ∘ x) label (tag high n) patch exact
            (next (k * v) (w * d) (Lower.bound u small rest)))
        where
        patch : Fin l → fst G × Fin n → fst G × Fin n
        patch j (z , s) = (z Z.· fst f (fst (x j))) , s
        exact : (t j : Fin l) → label t ≡ label j →
          T.∥ Σ[ y ∈ (fst A′ × Fin n) ] patch j (tag high n y) ≡ tag f n (x t) ∥₁
        exact t j h = T.map (λ { (z , l) → (z , snd (x t)) ,
          ≡-× (sym (pres· (snd f) (fst i z) (fst (x j))) ∙ cong (fst f) l) refl })
          (Up.translate (fst (x t)) (fst (x j)) (ctrl t j h))
