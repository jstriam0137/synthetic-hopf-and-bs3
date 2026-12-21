{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DiagonalToda where

-- For a repeated map of spheres, choose only one nullhomotopy.
-- The other is its k-fold suspension. The ordinary bracket may
-- have indeterminacy even when the diagonal bracket is a point.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (assoc; lCancel; lUnit)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero; _+_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (suspFun∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import StemSeven.EtaPre using (module With)
open import SuspensionComposition using (S)
open import HigherStems.TodaNullVariation using (module Adjunct)
import TodaTranslation
import TodaCoset
import DiagonalNull as N

up : {m n : ℕ} (k : ℕ) → S m →∙ S n → S (k + m) →∙ S (k + n)
up zero f = f
up (suc k) f = suspFun∙ (fst (up k f))

-- Signed suspension on loops in the mapping space.
D : (m n : ℕ) → Type₀
D m n = fst (π'Gr (suc m) (S n))

shift : (m n k : ℕ) → D m n → D (k + m) (k + n)
shift m n zero x = x
shift m n (suc k) x = GroupStr.inv (snd (π'Gr (suc (suc (k + m))) (S (suc (k + n)))))
  (fst (suspMapπ'Hom (suc (k + m))) (shift m n k x))

module Pair {m b d : ℕ} (f : S b →∙ S d) (g : S m →∙ S b) where
  Null : ℕ → Type₀
  Null k = up k f ∘∙ up k g ≡ const∙ _ _

  transport-null : (k : ℕ) → Null 0 → Null k
  transport-null zero p = p
  transport-null (suc k) p = N.lift (up k f) (up k g) (transport-null k p)

  delta : (k : ℕ) → Null k → Null k → D (k + m) (k + d)
  delta k p q = ∣ Adjunct.map (S (k + m)) (S (k + d)) (sym p ∙ q) ∣₂

  abstract
    difference : (k : ℕ) (p q : Null 0) →
      delta k (transport-null k p) (transport-null k q) ≡ shift m d k (delta 0 p q)
    difference zero p q = refl
    difference (suc k) p q =
      cong ∣_∣₂ (N.Pair.difference (up k f) (up k g) (transport-null k p) (transport-null k q))
      ∙ cong (λ z → GroupStr.inv (snd (π'Gr (suc (suc (k + m))) (S (suc (k + d)))))
          (fst (suspMapπ'Hom (suc (k + m))) z)) (difference k p q)

module Powers (k d : ℕ) (f : S (k + d) →∙ S d) where
  b = k + d
  m = k + b
  a = k + m
  g = up k f
  h = up k g
  module P = Pair f g
  module C = TodaCoset.For f g h
  open C using (L; R; G; pre; post)
  open C.B.K using (LeftNull; Candidate; Member)
  private
    module A = GroupStr (snd L)
    module X = GroupStr (snd G)
    module J = TodaTranslation.Adjunction (S m) (S d)
    open IsGroupHom

  diagonal : LeftNull → fst G
  diagonal p = C.B.K.value (p , P.transport-null k p)

  Interchange : Type₀
  Interchange = (x : fst L) → fst pre x ≡ fst post (shift m d k x)

  module Canonical (interchange : Interchange) where
    private
      abstract
        reverse : (p q : LeftNull) → P.delta 0 q p A.· P.delta 0 p q ≡ A.1g
        reverse p q = cong ∣_∣₂ (sym (J.product (sym q ∙ p) (sym p ∙ q))
          ∙ cong C.B.L.map (sym (assoc (sym q) p (sym p ∙ q))
            ∙ cong (sym q ∙_) (assoc p (sym p) q ∙ cong (_∙ q)
              (Cubical.Foundations.GroupoidLaws.rCancel p) ∙ sym (lUnit q)) ∙ lCancel q)
          ∙ C.B.L.unit)

        cancel : (p q : LeftNull) →
          fst pre (P.delta 0 q p) X.· fst post (P.delta k (P.transport-null k p) (P.transport-null k q))
            ≡ X.1g
        cancel p q = cong (fst pre (P.delta 0 q p) X.·_)
          (cong (fst post) (P.difference k p q) ∙ sym (interchange (P.delta 0 p q)))
          ∙ sym (pres· (snd pre) (P.delta 0 q p) (P.delta 0 p q))
          ∙ cong (fst pre) (reverse p q) ∙ pres1 (snd pre)

    abstract
      independent : (p q : LeftNull) → diagonal q ≡ diagonal p
      independent p q = cong ∣_∣₂ (C.B.difference p q (P.transport-null k p) (P.transport-null k q))
        ∙ cong (λ w → ∣ u ∘∙ w ∣₂ X.· (diagonal p X.· fst post v)) (With.to-normal h)
        ∙ cong (fst pre (P.delta 0 q p) X.·_) (π'-comm a {A = S d} (diagonal p) (fst post v))
        ∙ X.·Assoc (fst pre (P.delta 0 q p)) (fst post v) (diagonal p) ∙ cong (X._· diagonal p) (cancel p q) ∙ X.·IdL _
        where
        u : C.B.Left
        u = C.B.L.map (sym q ∙ p)
        v : fst R
        v = P.delta k (P.transport-null k p) (P.transport-null k q)

    choose : T.∥ LeftNull ∥₁ → Candidate
    choose exists = x , T.map (λ p → (p , P.transport-null k p) ,
      cong select (T.squash₁ T.∣ p ∣₁ exists)) exists
      where
      select = T.rec→Set X.is-set diagonal (λ p q → independent q p)
      x = select exists
