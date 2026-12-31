{-# OPTIONS --safe --cubical --guardedness #-}
module MatrixAdjunction where

-- Adjunction for a matrix symbol on a strict loop map. A single
-- transposition reverses the orientation of the resulting value.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
import TodaMatrix as M

private module MatrixSquare where
  -- A square on the left entry transports a matrix value with both
  -- tracks retained. The final vertical arrow preserves the point strictly.
  open import Cubical.Foundations.GroupoidLaws
  open import Cubical.HITs.Susp using (north; south; merid)
  import Cubical.HITs.PropositionalTruncation as T

  module Post {A B C D X : Pointed₀} {Y : Type₀} (d : B →∙ A)
      (f : C →∙ B) (g : D →∙ B) (b : X →∙ C) (c : X →∙ D) (u : typ A → Y) where
    U : A →∙ (Y , u (pt A))
    U = u , refl
    module P = M.Pair d f g b c
    module Q = M.Pair (U ∘∙ d) f g b c

    private
      module Side {Z : Pointed₀} (r : Z →∙ B) (p : d ∘∙ r ≡ const∙ Z A) where
        after : (U ∘∙ d) ∘∙ r ≡ const∙ _ _
        after = ∘∙-assoc U d r ∙ cong (U ∘∙_) p ∙ snd (post∘∙ Z U)

        at : (z : typ Z) → (λ i → fst (after i) z) ≡ cong u (λ i → fst (p i) z)
        at z = cong-∙ ev (∘∙-assoc U d r) (cong (U ∘∙_) p ∙ snd (post∘∙ Z U))
          ∙ sym (lUnit _) ∙ cong-∙ ev (cong (U ∘∙_) p) (snd (post∘∙ Z U)) ∙ sym (rUnit _)
          where
          ev : (Z →∙ (Y , u (pt A))) → Y
          ev h = fst h z

      module At (p : P.Left) (q : P.Right) (t : P.Match) where
        module L = Side f p
        module R = Side g q
        abstract
          path : Q.representative L.after R.after t ≡ U ∘∙ P.representative p q t
          path = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) k → square x k i })
            , rUnit refl)
            where
            square : (x : typ X) → Q.loop L.after R.after t x ≡ cong u (P.loop p q t x)
            square x = cong₂ (λ z (w : _ ≡ u (pt A)) → sym z ∙ cong (fst (U ∘∙ d)) (λ i → fst (t i) x) ∙ w)
                (L.at (fst b x)) (R.at (fst c x))
              ∙ sym (cong-∙ u (sym (λ i → fst (p i) (fst b x)))
                  (cong (fst d) (λ i → fst (t i) x) ∙ (λ i → fst (q i) (fst c x)))
                ∙ cong (sym (cong u (λ i → fst (p i) (fst b x))) ∙_)
                  (cong-∙ u (cong (fst d) (λ i → fst (t i) x)) (λ i → fst (q i) (fst c x))))

    abstract
      send : (x : P.Classes) → P.Member x → Q.Member (S.map (U ∘∙_) x)
      send x = T.map λ { (p , q , t , r) → Side.after f p , Side.after g q , t ,
        cong ∣_∣₂ (At.path p q t) ∙ cong (S.map (U ∘∙_)) r }

  module Shift {A B C D X Y : Pointed₀} (d : Y →∙ A) (v : B →∙ Y)
      (f : C →∙ B) (g : D →∙ B) (b : X →∙ C) (c : X →∙ D) where
    module P = M.Pair (d ∘∙ v) f g b c
    module Q = M.Pair d (v ∘∙ f) (v ∘∙ g) b c

    private
      module Side {Z : Pointed₀} (r : Z →∙ B) (p : (d ∘∙ v) ∘∙ r ≡ const∙ Z A) where
        after : d ∘∙ (v ∘∙ r) ≡ const∙ _ _
        after = sym (∘∙-assoc d v r) ∙ p
        at : (z : typ Z) → (λ i → fst (after i) z) ≡ (λ i → fst (p i) z)
        at z = cong-∙ (λ m → fst m z) (sym (∘∙-assoc d v r)) p ∙ sym (lUnit _)

      module At (p : P.Left) (q : P.Right) (t : P.Match) where
        module L = Side f p
        module R = Side g q
        mid : Q.Match
        mid = ∘∙-assoc v f b ∙ cong (v ∘∙_) t ∙ sym (∘∙-assoc v g c)
        abstract
          path : Q.representative L.after R.after mid ≡ P.representative p q t
          path = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) k → square x k i }) , refl)
            where
            at : (x : typ X) → (λ i → fst (mid i) x) ≡ cong (fst v) (λ i → fst (t i) x)
            at x = cong-∙ (λ m → fst m x) (∘∙-assoc v f b) (cong (v ∘∙_) t ∙ sym (∘∙-assoc v g c))
              ∙ sym (lUnit _) ∙ cong-∙ (λ m → fst m x) (cong (v ∘∙_) t) (sym (∘∙-assoc v g c))
              ∙ sym (rUnit _)
            square : (x : typ X) → Q.loop L.after R.after mid x ≡ P.loop p q t x
            square x i = sym (L.at (fst b x) i) ∙ cong (fst d) (at x i) ∙ R.at (fst c x) i

    abstract
      send : (x : P.Classes) → P.Member x → Q.Member x
      send x = T.map λ { (p , q , t , r) → Side.after f p , Side.after g q , At.mid p q t ,
        cong ∣_∣₂ (At.path p q t) ∙ r }

open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (Susp∙; north; south; merid; suspFun∙)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣ; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import SevenFibreHopf using (module Adj)
open import SuspendedClasses using (normalize)
import TodaMatrixSuspension as Suspension
import TodaMatrixRaise as Raise

module Over (A : Pointed₀) where
  Y = Susp∙ (typ A)
  Z = Ω Y

  ε : Susp∙ (typ Z) →∙ Y
  fst ε north = north
  fst ε south = north
  fst ε (merid q i) = q i
  snd ε = refl

  abstract
    evaluate : (n : ℕ) (g : S₊∙ (suc n) →∙ Z) →
      ε ∘∙ suspFun∙ (fst g) ≡ botᵣ {A = A} (suc n) g
    evaluate n g = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , sym (rUnit refl))

    adjoint : (n : ℕ) (x : π' (suc n) Z) →
      fst (π'∘∙Hom (suc n) ε) (fst (suspMapπ'Hom n) x) ≡ fst (Adj.up A n) x
    adjoint n = S.elim (λ _ → S.isSetPathImplicit) λ g → cong ∣_∣₂
      (cong (ε ∘∙_) (sym (normalize n g)) ∙ evaluate n g)

  module For {a b c : ℕ} (e : typ Y → typ Y) (base : e north ≡ north)
      (D : Z →∙ Z) (square : ε ∘∙ suspFun∙ (fst D) ≡ (e , base) ∘∙ ε)
      (f : S₊∙ (suc b) →∙ Z) (g : S₊∙ (suc c) →∙ Z)
      (u : S₊∙ (suc a) →∙ S₊∙ (suc b)) (v : S₊∙ (suc a) →∙ S₊∙ (suc c)) where
    module B = M.Pair D f g u v
    E : Y →∙ Y
    E = e , base
    private
      module L = Suspension.OnSphere D f g u v
      module G = GroupStr (snd (π'Gr (suc (suc a)) Y))
      module P = MatrixSquare.Post (suspFun∙ (fst D)) (suspFun∙ (fst f)) (suspFun∙ (fst g))
        (suspFun∙ (fst u)) (suspFun∙ (fst v)) (fst ε)
      module Q = MatrixSquare.Shift E ε (suspFun∙ (fst f)) (suspFun∙ (fst g))
        (suspFun∙ (fst u)) (suspFun∙ (fst v))
      module R = Raise.Change E (ε ∘∙ suspFun∙ (fst f)) (ε ∘∙ suspFun∙ (fst g))
        (suspFun∙ (fst u)) (suspFun∙ (fst v))
      post = π'∘∙Hom (suc (suc a)) ε

      abstract
        central : (x : B.Classes) → B.Member x → Q.Q.Member (G.inv (fst (Adj.up A (suc a)) x))
        central x m = subst Q.Q.Member
          (IsGroupHom.presinv (snd post) (fst L.E x) ∙ cong G.inv (adjoint (suc a) x))
          (Q.send (fst post (L.G.inv (fst L.E x))) (subst (λ d → M.Pair.Member d (suspFun∙ (fst f)) (suspFun∙ (fst g))
            (suspFun∙ (fst u)) (suspFun∙ (fst v)) (fst post (L.G.inv (fst L.E x)))) square (P.send (L.G.inv (fst L.E x)) (L.member x m))))

    abstract
      send : (d : Y →∙ Y) (F : S₊∙ (suc (suc b)) →∙ Y) (H : S₊∙ (suc (suc c)) →∙ Y)
        (U : S₊∙ (suc (suc a)) →∙ S₊∙ (suc (suc b)))
        (V : S₊∙ (suc (suc a)) →∙ S₊∙ (suc (suc c))) →
        ∣ E ∣₂ ≡ ∣ d ∣₂ → fst (Adj.up A b) ∣ f ∣₂ ≡ ∣ F ∣₂ → fst (Adj.up A c) ∣ g ∣₂ ≡ ∣ H ∣₂ →
        ∣ suspFun∙ (fst u) ∣₂ ≡ ∣ U ∣₂ → ∣ suspFun∙ (fst v) ∣₂ ≡ ∣ V ∣₂ →
        (x : B.Classes) → B.Member x → M.Pair.Member d F H U V (G.inv (fst (Adj.up A (suc a)) x))
      send d F H U V m n p q r x = λ y → R.send d F H U V m
        (cong ∣_∣₂ (evaluate b f) ∙ n) (cong ∣_∣₂ (evaluate c g) ∙ p) q r _ (central x y)
