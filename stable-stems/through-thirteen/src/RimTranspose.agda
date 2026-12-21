{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimTranspose where

-- Adjunction on free mapping spaces detects loops after removing
-- the path at the base meridian. The removed term lies in π₂.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid; Susp; Susp∙; suspFun; suspFun∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂; ∥_∥₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Relation.Nullary using (¬_)

open import Cubical.Data.Empty using (⊥; isProp⊥)
import Cubical.HITs.Truncation as Tr
open import SuspendedClasses using (pointed)
open import RimWalk
open Walk

module _ {X Z : Type₀} (x₀ : X) (z : Z) (conn : isConnected 4 Z)
  (m : Path (X → z ≡ z) (λ _ → refl) (λ _ → refl)) where
  private
    normalize : (F : Susp X → Z) (a : z ≡ F north) → X → z ≡ z
    normalize F a x = a ∙ cong F (merid x) ∙ sym (cong F (merid x₀)) ∙ sym a

    N : (X → z ≡ z) → X → z ≡ z
    N t = normalize (adj t) refl
    V : (z ≡ z) → X → z ≡ z
    V a = normalize (adj (λ _ → refl)) a

    compare : cong adj m ≡ refl → T.∥ cong N m ≡ refl ∥₁
    compare h = Tr.rec T.squash₁ (λ u → T.∣ shift ∙ cong (cong V) u ∣₁)
      (fst (isConnectedPath 1 (isConnectedPath 2 (isConnectedPath 3 conn z z) refl refl) b refl))
      where
      b : Path (z ≡ z) refl refl
      b i j = h j i north
      shift : cong N m ≡ cong V b
      shift j i = normalize (h j i) (λ t → h (j ∧ t) i north)

    shrink : (a : z ≡ z) → (refl ∙ a ∙ sym refl ∙ sym refl) ≡ a
    shrink a = sym (lUnit _) ∙ cong (a ∙_) (sym (lUnit refl)) ∙ sym (rUnit a)

    erase : cong N m ≡ refl → (λ i → m i x₀) ≡ refl → m ≡ refl
    erase h u = transport (λ j → Path (base j ≡ base j) (loop j) refl) (sym change ∙ h)
      where
      base : (λ (_ : X) → refl ∙ refl ∙ sym refl ∙ sym refl) ≡ (λ _ → refl)
      base = funExt λ _ → shrink refl
      loop : PathP (λ i → base i ≡ base i) (λ i x → refl ∙ m i x ∙ sym refl ∙ sym refl) m
      loop j i x = shrink (m i x) j
      change : cong N m ≡ (λ i x → refl ∙ m i x ∙ sym refl ∙ sym refl)
      change j i x = refl ∙ m i x ∙ sym (u j i) ∙ sym refl

  abstract
    reflect-adj : cong adj m ≡ refl → T.∥ m ≡ refl ∥₁
    reflect-adj h = Tr.rec T.squash₁ (λ u → T.map (λ r → erase r u) (compare h))
      (fst (isConnectedPath 1 (isConnectedPath 2 (isConnectedPath 3 conn z z) refl refl)
        (λ i → m i x₀) refl))

module Rise {X C B Z : Type₀} {z : Z} {f : C → z ≡ z} {d : C → C} {h : B → C}
  {r : X → C} {s : X → B} (w : Walk {z = refl} f d h r s) where
  private
    L : adj f ∘ suspFun d ≡ (λ _ → z)
    L = funExt λ { north → refl ; south → refl ; (merid x t) j → l w j x t }
    E : suspFun d ∘ suspFun r ≡ suspFun h ∘ suspFun s
    E = funExt λ { north → refl ; south → refl ; (merid x t) j → merid (e w j x) t }
    Q : adj f ∘ suspFun h ≡ (λ _ → z)
    Q = funExt λ { north → refl ; south → refl ; (merid x t) j → q w j x t }

  up : Walk {z = z} (adj f) (suspFun d) (suspFun h) (suspFun r) (suspFun s)
  up = square L E Q

  private
    M : (λ (_ : Susp X) → z) ≡ adj (λ _ → refl)
    M = funExt λ { north → refl ; south → refl ; (merid x t) → refl }
    U : adj f ∘ suspFun d ∘ suspFun r ≡ adj (f ∘ d ∘ r)
    U = funExt λ { north → refl ; south → refl ; (merid x t) → refl }
    V : adj f ∘ suspFun h ∘ suspFun s ≡ adj (f ∘ h ∘ s)
    V = funExt λ { north → refl ; south → refl ; (merid x t) → refl }
    P = cong (_∘ r) (l w)
    R = cong (f ∘_) (e w)
    S = cong (_∘ s) (q w)

    left : PathP (λ i → U i ≡ M i) (cong (_∘ suspFun r) L) (cong adj P)
    left i j x = helper x i j
      where
      helper : (x : Susp X) → PathP (λ t → U t x ≡ M t x)
        (λ t → L t (suspFun r x)) (λ t → adj (P t) x)
      helper north = refl
      helper south = refl
      helper (merid a t) = refl

    right : PathP (λ i → V i ≡ M i) (cong (_∘ suspFun s) Q) (cong adj S)
    right i j x = helper x i j
      where
      helper : (x : Susp X) → PathP (λ t → V t x ≡ M t x)
        (λ t → Q t (suspFun s x)) (λ t → adj (S t) x)
      helper north = refl
      helper south = refl
      helper (merid a t) = refl

    middle : PathP (λ i → U i ≡ V i) (cong (adj f ∘_) E) (cong adj R)
    middle i j x = helper x i j
      where
      helper : (x : Susp X) → PathP (λ t → U t x ≡ V t x)
        (λ t → adj f (E t x)) (λ t → adj (R t) x)
      helper north = refl
      helper south = refl
      helper (merid a t) = refl

    compare-up : p up ≡ refl → cong adj (p w) ≡ refl
    compare-up h = cong-∙ adj (sym P) (R ∙ S) ∙ cong (sym (cong adj P) ∙_) (cong-∙ adj R S)
      ∙ transport (λ j → Path (M j ≡ M j) (sym (left j) ∙ middle j ∙ right j) refl) h

  abstract
    survives : (x₀ : X) (conn : isConnected 4 Z) → Live w → Live up
    survives x₀ conn live zero = T.rec isProp⊥ (λ h →
      T.rec isProp⊥ (λ u → live (cong (λ m → ∣ render m ∣₂) u
        ∙ pointed (isConnectedPath 3 conn z z) _ _ (funExt λ
          { north → refl ; south → refl ; (merid x t) → refl })))
        (reflect-adj x₀ z conn (p w) (compare-up h)))
      (unrender {X = Susp∙ X} {Z = Z , z} (isConnectedSubtr 3 1 conn) (p up) zero)

  module Along {W : Type₀} (g : Z → W) where
    private
      T₀ : (X → z ≡ z) → Susp X → W
      T₀ t = g ∘ adj t
      T₁ : (X → z ≡ z) → Susp X → W
      T₁ t = adj (cong g ∘ t)
      nat : T₀ ≡ T₁
      nat = funExt λ t → funExt λ { north → refl ; south → refl ; (merid x i) → refl }

    abstract
      backwards : (x₀ : X) (conn : isConnected 4 W) →
        cong (g ∘_) (p up) ≡ refl → T.∥ cong ((cong g) ∘_) (p w) ≡ refl ∥₁
      backwards x₀ conn h = reflect-adj x₀ (g z) conn (cong ((cong g) ∘_) (p w))
        (transport (λ j → cong (nat j) (p w) ≡ refl)
          (cong-∙ T₀ (sym P) (R ∙ S) ∙ cong (sym (cong T₀ P) ∙_) (cong-∙ T₀ R S)
            ∙ sym (cong-∙ (g ∘_) (sym (cong adj P)) (cong adj R ∙ cong adj S)
              ∙ cong (sym (cong T₀ P) ∙_) (cong-∙ (g ∘_) (cong adj R) (cong adj S)))
            ∙ transport (λ j → cong (g ∘_) (sym (left j) ∙ middle j ∙ right j) ≡ refl) h))
