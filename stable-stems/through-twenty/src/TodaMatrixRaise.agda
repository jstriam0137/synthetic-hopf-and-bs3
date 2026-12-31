{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TodaMatrixRaise where

-- The two sign changes cancel on double suspension.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.Susp using (suspFun∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HigherStems.ScalarComposition using (degree)
open import HigherStems.SuspendedDegree using (ordinary-degree-class)
open import SuspensionComposition using (S; iterate; raise)
open import SuspendedClasses using (normalize)
open import TodaMatrix using (module Pair)
import TodaMatrixSuspension as Suspension
open ST using (∣_∣₂)

module Change {A B C D X : Pointed₀} (d : B →∙ A)
  (f : C →∙ B) (g : D →∙ B) (b : X →∙ C) (c : X →∙ D) where
  module Start = Pair d f g b c

  abstract
    send : (d' : B →∙ A) (f' : C →∙ B) (g' : D →∙ B) (b' : X →∙ C) (c' : X →∙ D)
      → ∣ d ∣₂ ≡ ∣ d' ∣₂ → ∣ f ∣₂ ≡ ∣ f' ∣₂ → ∣ g ∣₂ ≡ ∣ g' ∣₂
      → ∣ b ∣₂ ≡ ∣ b' ∣₂ → ∣ c ∣₂ ≡ ∣ c' ∣₂
      → (x : Start.Classes) → Start.Member x → Pair.Member d' f' g' b' c' x
    send d' f' g' b' c' l u v w z x m =
      T.rec T.squash₁ (λ (p : d ≡ d') →
      T.rec2 T.squash₁ (λ (q : f ≡ f') (r : g ≡ g') →
      T.rec2 T.squash₁ (λ (s : b ≡ b') (t : c ≡ c') →
        transport (λ i → Pair.Member (p i) (q i) (r i) (s i) (t i) x) m)
        (Iso.fun ST.PathIdTrunc₀Iso w) (Iso.fun ST.PathIdTrunc₀Iso z))
        (Iso.fun ST.PathIdTrunc₀Iso u) (Iso.fun ST.PathIdTrunc₀Iso v))
        (Iso.fun ST.PathIdTrunc₀Iso l)

module By {m n l d : ℕ} (k : ℕ) (f : S l →∙ S d) (g : S n →∙ S d)
  (b : S m →∙ S l) (c : S m →∙ S n) where
  module Start = Pair (degree d k) f g b c
  module End (j : ℕ) = Pair (degree (j + d) k)
    (raise l d j f) (raise n d j g) (raise m l j b) (raise m n j c)

  private
    module A = Suspension.OnSphere (degree d k) f g b c using (member)
    module C = Change (suspFun∙ (fst (degree d k))) (suspFun∙ (fst f)) (suspFun∙ (fst g))
      (suspFun∙ (fst b)) (suspFun∙ (fst c)) using (send)
    module V = GroupStr (snd (π'Gr (suc (suc m)) (S (suc d))))

  abstract
    one : (x : Start.Classes) → Start.Member x → End.Member 1 (V.inv (fst (iterate (suc m) d 1) x))
    one x p = C.send (degree (suc d) k) (suspMap l f) (suspMap n g) (suspMap m b) (suspMap m c)
      (ordinary-degree-class d k) (cong ∣_∣₂ (normalize l f)) (cong ∣_∣₂ (normalize n g))
      (cong ∣_∣₂ (normalize m b)) (cong ∣_∣₂ (normalize m c)) _ (A.member x p)

module Twice {m n l d : ℕ} (k : ℕ) (f : S l →∙ S d) (g : S n →∙ S d)
  (b : S m →∙ S l) (c : S m →∙ S n) where
  private
    module A = By k f g b c
    module B = By k (suspMap l f) (suspMap n g) (suspMap m b) (suspMap m c) using (one)
    top = π'Gr (suc (suc (suc m))) (S (suc (suc d)))
    E = suspMapπ'Hom {A = S (suc d)} (suc (suc m))
    module V = GroupStr (snd top)
  abstract
    two : (x : A.Start.Classes) → A.Start.Member x → A.End.Member 2 (fst (iterate (suc m) d 2) x)
    two x p = subst (A.End.Member 2)
      (cong V.inv (IsGroupHom.presinv (snd E) _) ∙ GroupTheory.invInv top _)
      (B.one _ (A.one x p))

module Four {m n l d : ℕ} (k : ℕ) (f : S l →∙ S d) (g : S n →∙ S d)
  (b : S m →∙ S l) (c : S m →∙ S n) where
  private
    module A = By k f g b c using (module End; module Start)
    module B = Twice k f g b c using (two)
    module C = Twice k (raise l d 2 f) (raise n d 2 g) (raise m l 2 b) (raise m n 2 c) using (two)

  abstract
    four : (x : A.Start.Classes) → A.Start.Member x → A.End.Member 4 (fst (iterate (suc m) d 4) x)
    four x p = C.two _ (B.two x p)
