{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyRelativeRestriction where

-- A class descending from the third stage has only one additional
-- direction in degrees 60 through 62. In degree 63 one must also test
-- the reduction of the auxiliary integral coordinate.

open import Cubical.Foundations.Prelude

private module TwentyRelativeSupplement where
  -- The only missing letters in degrees 60 through 63.
  open import Cubical.Data.Bool using (Bool; false; true; if_then_else_)
  open import Cubical.Data.Nat using (ℕ; _≡ᵇ_)
  open import Cubical.Data.Nat.Order using (≤-refl)
  open import Cubical.Data.List using (_∷_; [])
  open import SteenrodChains
  open import SteenrodBasisCoverage
  open import StableProfiles using (P3)
  open import TwentyRelativeDomain using (P)
  open import TwentyRelativeCertificate using (Rows₀)
  import ColumnSupplement as S

  data Slot : Type where
    m m₁ m₂ m₃ : Slot

  weight₀ : Slot → ℕ
  weight₀ m = 17
  weight₀ m₁ = 18
  weight₀ m₂ = 19
  weight₀ m₃ = 20

  missing : Slot → Key
  missing m = 5 # []
  missing m₁ = 5 # (1 ∷ [])
  missing m₂ = 5 # (2 ∷ [])
  missing m₃ = 5 # (3 ∷ [])

  s : Bool → Matrix
  s l (5 # (2 ∷ 1 ∷ [])) = (5 # []) ∷ []
  s l (5 # _) = []
  s true (6 # (2 ∷ [])) = (6 # (2 ∷ [])) ∷ (5 # []) ∷ []
  s l t = t ∷ []

  include : Bool → Key → Bool
  include true (6 # []) = true
  include l (5 # (2 ∷ 1 ∷ [])) = false
  include l (5 # _) = true
  include l t = false

  module At (l : Bool) (a : Slot) where
    d = weight₀ a
    confirmed = S.ok P d (Rows₀ l) (s l) (include l) (missing a)
    applies : Key → Bool
    applies t = if weight P3 t ≡ᵇ d then confirmed t else true

  private
    computed : (l : Bool) (a : Slot) → check P3 (weight₀ a) (At.applies l a) ≡ true
    computed false m = refl
    computed false m₁ = refl
    computed false m₂ = refl
    computed false m₃ = refl
    computed true m = refl
    computed true m₁ = refl
    computed true m₂ = refl
    computed true m₃ = refl

  abstract
    certificate : (l : Bool) (a : Slot) (t : Key) → Basic P3 (weight₀ a) t → True (At.confirmed l a t)
    certificate l a t h = subst True (finish a (At.confirmed l a t)) ( subst (λ u → True (if u ≡ᵇ weight₀ a then At.confirmed l a t else true))
      (snd (fst h)) (covers P3 (weight₀ a) (At.applies l a) (holds (computed l a)) (weight₀ a) ≤-refl t h))
      where
      finish : (a : Slot) (b : Bool) → (if weight₀ a ≡ᵇ weight₀ a then b else true) ≡ b
      finish m b = refl
      finish m₁ b = refl
      finish m₂ b = refl
      finish m₃ b = refl

open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Nat using (_+_)
open import Cubical.Data.Nat.Order using (_≤_)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open import AdamsStage using (Spots; module State)
open import AdamsTerms using (H; module At)
open import StableProfiles using (P2; P3; R3)
open import TwentyRelativeDomain
open import TwentyRelativeEvaluation using (module L; module J; module With; module Pull)
open import TwentyRelativeCertificate using (module Fixed)
open TwentyRelativeSupplement using (Slot; m; m₁; m₂; m₃; weight₀; missing; s; include; certificate)
import TwentyRelativeStage as Stage
import IntegralCoordinateKernel
import ColumnSupplement
import BinarySubspace as Sub
open ST using (∣_∣₂)
open IsGroupHom

private
  bound : (a : Slot) → weight₀ a ≤ 32
  bound m = 15 , refl
  bound m₁ = 14 , refl
  bound m₂ = 13 , refl
  bound m₃ = 12 , refl

  range : (a : Slot) → 3 + (42 + weight₀ a) ≤ 86
  range m = 24 , refl
  range m₁ = 23 , refl
  range m₂ = 22 , refl
  range m₃ = 21 , refl

module Over (l : Bool) (X : Pointed₀) (o : Spots P3 42 X)
  (ready : State.Ready P3 42 X o 32)
  (presented : State.From.Presented P3 42 X o P2 R3 32) where
  module A = Stage.At l X o ready presented
  module C = A.C
  module Origin = A.A
  module S = Fixed l
  private module U = With l using (module Sub)
  private
    module Top = IntegralCoordinateKernel.At.Over 62 X (isConnectedSubtr 3 41 (fst ready))
      using (module Cases)

  module Degree (a : Slot) where
    u = weight₀ a
    d = 43 + u
    private module J' = J.AtDegree.InRange u (range a) using (generate)
    private
      module V = ColumnSupplement.At (L.strand u) (J.strand u) S.row (U.Sub.map u)
        (Pull.realizes l u) (s l) (include l) (missing a) (certificate l a) J'.generate
        using (module Span)

    to-X = Origin.read u
    to-B = coHomHom∙ {G = ℤ/2} d C.p
    section = coHomHom∙ {G = ℤ/2} d C.j
    restriction = coHomHom∙ {G = ℤ/2} d C.projection
    old = compGroupHom to-X to-B
    point : fst (H C.next d)
    point = fst restriction (fst old (J.term u (missing a)))

    abstract
      reads : (x : fst (H J.L d)) → fst section (fst old x) ≡ fst to-X x
      reads x = Exact.Functor.compose ℤ/2 d C.j C.p (fst to-X x)
        ∙ Exact.Functor.homotopy ℤ/2 d (C.p ∘∙ C.j) (idfun∙ X) (λ _ → refl) (fst to-X x)
        ∙ Exact.Functor.identity ℤ/2 d X (fst to-X x)

      zero : (x : fst (H L.L d)) → isInKer restriction (fst (A.D.read u) x)
      zero x = Exact.Functor.compose ℤ/2 d C.projection C.F.q x
        ∙ Exact.Functor.homotopy ℤ/2 d (C.F.q ∘∙ C.projection) (const∙ _ _) snd x
        ∙ Exact.Functor.constant ℤ/2 d C.next L.L x

    module For (E : Sub.Subspace (H C.next d)) (axis : Sub.has E point)
      (aux : (x : fst (H C.B d)) → isInKer section x → Sub.has E (fst restriction x)) where
      private
        R' = Sub.pull E restriction
        S' = Sub.pull R' old
        abstract
          image : (v : fst (H L.L d)) → Sub.has S' (fst (U.Sub.map u) v)
          image v = Sub.image R' section (At.red-two C.B d) aux (fst (A.D.read u) v)
            (fst old (fst (U.Sub.map u) v)) (A.comparison u v ∙ sym (reads (fst (U.Sub.map u) v)))
            (subst (Sub.has E) (sym (zero v)) (Sub.base E))

          full : (y : fst (H J.L d)) → Sub.has S' y
          full = V.Span.all-elements (Sub.has S') (Sub.prop S') (Sub.base S') (Sub.add S') axis image

      abstract
        covers : (x : fst (H C.B d)) → Sub.has E (fst restriction x)
        covers x = T.rec (Sub.prop R' x) (λ { (v , e) →
          Sub.image R' section (At.red-two C.B d) aux (fst old v) x (reads v ∙ e) (full v) })
          (fst (snd (snd ready)) u (bound a) (fst section x))

  module Bottom = Degree m
  module Middle = Degree m₁
  module Second = Degree m₂
  module End = Degree m₃

  integral : fst (H C.next 63)
  integral = fst End.restriction ∣ I.s ∘∙ C.q ∣₂

  abstract
    bottom : (E : Sub.Subspace (H C.next 60)) → Sub.has E Bottom.point →
      (x : fst (H C.B 60)) → Sub.has E (fst Bottom.restriction x)
    bottom E p = Bottom.For.covers E p λ x e → subst (Sub.has (Sub.pull E Bottom.restriction))
      (sym (C.A.low 60 (2 , refl) x e)) (Sub.base (Sub.pull E Bottom.restriction))

    middle : (E : Sub.Subspace (H C.next 61)) → Sub.has E Middle.point →
      (x : fst (H C.B 61)) → Sub.has E (fst Middle.restriction x)
    middle E p = Middle.For.covers E p λ x e → subst (Sub.has (Sub.pull E Middle.restriction))
      (sym (C.A.low 61 (1 , refl) x e)) (Sub.base (Sub.pull E Middle.restriction))

    second : (E : Sub.Subspace (H C.next 62)) → Sub.has E Second.point →
      (x : fst (H C.B 62)) → Sub.has E (fst Second.restriction x)
    second E p = Second.For.covers E p λ x e → subst (Sub.has (Sub.pull E Second.restriction))
      (sym (C.A.low 62 (0 , refl) x e)) (Sub.base (Sub.pull E Second.restriction))

    end : (E : Sub.Subspace (H C.next 63)) → Sub.has E End.point → Sub.has E integral →
      (x : fst (H C.B 63)) → Sub.has E (fst End.restriction x)
    end E p q = End.For.covers E p (Top.Cases.kernel
      (Sub.has B) (Sub.prop B) (Sub.base B) q)
      where
      B : Sub.Subspace (H C.B 63)
      B = Sub.pull E End.restriction
