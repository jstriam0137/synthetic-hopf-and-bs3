{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NuStarMirrorSuspension where

-- Normalize the comparison on S²⁶ against the named Toda brackets on
-- S¹⁵ and S⁴⁶.  The 11 suspensions on the reversed side introduce a
-- minus sign, cancelled by the reversal itself.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed

private module NuStarMirror where
  -- Compare the two orientations of the Toda bracket on S²⁶.
  -- Suspending ordinary maps first isolates the one sign in the
  -- reversed middle factor from the suspension signs of the bracket.

  private module NuStarMirrorAxes where
    -- Joining σ₉, 2σ₁₀ and ν₅ gives the two opposite brackets on S²⁶.
    -- The only negative orientation occurs in the reversed middle map.
    open import Cubical.Foundations.Function using (_∘_; idfun)
    open import Cubical.HITs.Join using (join→)
    open import Cubical.HITs.Susp using (north)
    open import Cubical.HITs.Sn.Base using (S₊; ptSn)
    open import SuspensionComposition using (S; module Along)
    open import SphereJoinRow using (module Vertical; horizontal; up)
    open import TodaMirror using (Mirror)
    open import ThreeFactorMirror using (module Adjacent)
    open Adjacent using (Null; split-left; split-right; joined)

    module At (a : S 15 →∙ S 8) (d : S 16 →∙ S 9) (s : S 7 →∙ S 4) where
      module D = Vertical 16 9 15 d refl refl (Along.ordinary 16 9 15 d) refl
      module E = Vertical 16 9 8 d refl refl (Along.ordinary 16 9 8 d) refl
      module G = Vertical 7 4 9 s refl refl (Along.ordinary 7 4 9 s) refl
      module R = Vertical 7 4 33 s refl refl (Along.ordinary 7 4 33 s) refl
      module L = Vertical 7 4 19 s refl refl (Along.ordinary 7 4 19 s) refl

      a₀ = up 15 8 9 a
      a₁ = up 15 8 16 a
      d₀ = up 16 9 7 d

      F = up 26 19 4 a₀
      K = up 33 26 7 a₁
      d₁ = up 33 26 4 D.positive
      d₂ = up 26 19 7 E.opposite
      G₁ = R.positive
      G₂ = L.positive

      private
        abstract
          left : (a₀ ∘∙ D.positive ≡ const∙ _ _) → Null (join→ (fst a) (fst d))
          left t = subst Null (sym (split-left (fst a) (fst d))) (transport
            (λ i → Null (horizontal 15 8 9 a (~ i) ∘ D.even 216 refl (~ i))) (north , λ x i → fst (t i) x))

          right : (G.positive ∘∙ d₀ ≡ const∙ _ _) → Null (join→ (fst d) (fst s))
          right t = subst Null (sym (split-right (fst d) (fst s))) (transport
            (λ i → Null (G.even 65 refl (~ i) ∘ horizontal 16 9 7 d (~ i))) (north , λ x i → fst (t i) x))

          inner : Null (join→ (fst a) (fst d)) → Null (join→ (fst d) (fst s)) →
            Mirror (join→ (fst a₀) (idfun _)) (join→ (fst D.positive) (idfun _))
              (join→ (idfun _) (fst s)) (join→ (idfun _) (fst s))
              (join→ (fst E.opposite) (idfun _)) (join→ (fst a₁) (idfun _))
          inner l r = transport (λ i → Mirror
            (join→ (horizontal 15 8 9 a i) (idfun _)) (join→ (D.even 216 refl i) (idfun _))
            (join→ (idfun _) (fst s)) (join→ (idfun _) (fst s))
            (join→ (E.odd 121 refl i) (idfun _)) (join→ (horizontal 15 8 16 a i) (idfun _)))
            (joined (fst a) (fst d) (fst s) north l r)

      abstract
        diagram : (p : a₀ ∘∙ D.positive ≡ const∙ _ _) (t : G.positive ∘∙ d₀ ≡ const∙ _ _) →
          Mirror (fst F) (fst d₁) (fst G₁) (fst G₂) (fst d₂) (fst K)
        diagram p q = transport (λ i → Mirror
            (horizontal 26 19 4 a₀ i) (horizontal 33 26 4 D.positive i) (R.even 221 refl i)
            (L.even 130 refl i) (horizontal 26 19 7 E.opposite i) (horizontal 33 26 7 a₁ i))
          (inner (left p) (right q))

  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
  open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
  import Cubical.HITs.SetTruncation as ST
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Connected using (isConnectedSubtr)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; -Π; ∙Π; 1π')
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
  open import SuspensionComposition using (S; raise; iterate; module Along)
  open import JoinInterchange using (normalize-many)

  import TodaMirror
  open ST using (∣_∣₂)
  open IsGroupHom

  private
    abstract
      free : {A B : Pointed₀} {l r : A →∙ B} → ∣ l ∣₂ ≡ ∣ r ∣₂ → T.∥ fst l ≡ fst r ∥₁
      free p = T.map (cong fst) (Iso.fun ST.PathIdTrunc₀Iso p)

      double : (m n k : ℕ) (f : S m →∙ S n) →
        ∣ Along.ordinary m n k (∙Π f f) ∣₂ ≡ ∣ ∙Π (raise m n k f) (raise m n k f) ∣₂
      double m n k f = sym (Along.computes m n k (∙Π f f)) ∙ pres· (snd E) ∣ f ∣₂ ∣ f ∣₂
        ∙ cong₂ A._·_ step step
        where
        module A = GroupStr (snd (π'Gr (k + m) (S (k + n))))
        E : GroupHom (π'Gr m (S n)) (π'Gr (k + m) (S (k + n)))
        E = iterate m n k
        step : fst E ∣ f ∣₂ ≡ ∣ raise m n k f ∣₂
        step = Along.computes m n k f ∙ cong ∣_∣₂ (normalize-many m n k f)

  module For (σ : S 14 →∙ S 7) (ν : S 6 →∙ S 3) where
    a = raise 14 7 1 σ
    b = raise 14 7 2 σ
    c = raise 6 3 1 ν
    d = ∙Π b b
    module Ax = NuStarMirrorAxes.At a d c

    F = raise 15 8 17 a
    m = raise 16 9 23 b
    D = ∙Π m m
    G = raise 7 4 35 c
    H = raise 7 4 21 c
    K = raise 15 8 27 a
    l = raise 16 9 19 b
    E = -Π (∙Π l l)
    module Target = TodaMirror.On
      (isConnectedSubtr 3 24 (sphereConnected 26))
      (isConnectedSubtr 3 31 (sphereConnected 33))
      (isConnectedSubtr 3 27 (sphereConnected 29))
      F D G H E K

    private
      module A = GroupStr (snd (π'Gr 35 (S 28)))
      module B = GroupStr (snd (π'Gr 25 (S 15)))
      t = Along.ordinary 16 9 9 d
      u = iterate 25 18 10

      abstract
        negative : ∣ Ax.d₂ ∣₂ ≡ ∣ E ∣₂
        negative = sym (Along.computes 25 18 10 (-Π t)) ∙ presinv (snd u) ∣ t ∣₂
          ∙ cong A.inv (Along.computes 25 18 10 t ∙ double 16 9 19 b)

        adjust : fst Ax.d₁ ≡ fst D → fst Ax.d₂ ≡ fst E →
          Ax.a₀ ∘∙ Ax.D.positive ≡ const∙ _ _ → Ax.G.positive ∘∙ Ax.d₀ ≡ const∙ _ _ → Target.Info
        adjust t l p q = transport (λ i → TodaMirror.Mirror
          (fst (normalize-many 15 8 17 a i)) (t i) (fst (normalize-many 7 4 35 c i))
          (fst (normalize-many 7 4 21 c i)) (l i) (fst (normalize-many 15 8 27 a i))) (Ax.diagram p q)

        left : ∣ raise 15 8 11 a ∘∙ ∙Π (raise 16 9 17 b) (raise 16 9 17 b) ∣₂ ≡ 1π' 34 →
          ∣ Ax.a₀ ∘∙ Ax.D.positive ∣₂ ≡ 1π' 34
        left p = cong ∣_∣₂ (cong (_∘∙ Ax.D.positive) (normalize-many 15 8 11 a))
          ∙ cong (fst (π'∘∙Hom 33 (raise 15 8 11 a))) (double 16 9 17 b) ∙ p

        right : ∣ raise 7 4 11 c ∘∙ raise 16 9 9 b ∣₂ ≡ 1π' 26 →
          ∣ Ax.G.positive ∘∙ Ax.d₀ ∣₂ ≡ 1π' 26
        right q = cong ∣_∣₂ (cong (_∘∙ Ax.d₀) (normalize-many 7 4 11 c))
          ∙ cong (fst post) (double 16 9 9 b)
          ∙ pres· (snd post) ∣ y ∣₂ ∣ y ∣₂ ∙ cong₂ B._·_ q q ∙ B.·IdR _
          where
          post : GroupHom (π'Gr 25 (S 18)) (π'Gr 25 (S 15))
          post = π'∘∙Hom 25 (raise 7 4 11 c)
          y : S 25 →∙ S 18
          y = raise 16 9 9 b

    abstract
      compare : ∣ raise 15 8 11 a ∘∙ ∙Π (raise 16 9 17 b) (raise 16 9 17 b) ∣₂ ≡ 1π' 34 →
        ∣ raise 7 4 11 c ∘∙ raise 16 9 9 b ∣₂ ≡ 1π' 26 → T.∥ Target.Result ∥₁
      compare p q = T.rec2 T.squash₁ (λ a b → T.rec2 T.squash₁
        (λ v w → Target.compare (adjust a b v w))
        (Iso.fun ST.PathIdTrunc₀Iso (left p)) (Iso.fun ST.PathIdTrunc₀Iso (right q)))
        (free (double 16 9 23 b)) (free negative)

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; -Π; ∙Π)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import SuspensionComposition using (S; raise; iterate)
open import SpectrumDescent using (outer)
open import ReadSuspensions using (on-map)
open import DoubledCone using (module LevelAt)
import IndexedSuspensions as I

import StableTodaLift
import TodaIndeterminacy
import HigherStems.Toda as Br
open IsGroupHom
open ST using (∣_∣₂)

Y = π'Gr 43 (S 25)
X = π'Gr 32 (S 14)
Z = π'Gr 63 (S 45)
up = outer 42 25 20
down = outer 31 14 11
module V = GroupStr (snd Y)

private
  abstract
    move : {a b c d : ℕ} {u u' : S c →∙ S d} {v v' : S b →∙ S c} {w w' : S a →∙ S b}
      {x : Br.Bracket.Classes u v w} →
      u ≡ u' → ∣ v ∣₂ ≡ ∣ v' ∣₂ → w ≡ w' →
      Br.Bracket.Member u v w x → Br.Bracket.Member u' v' w' x
    move {u = u} {v = v} {v' = v'} {x = x} p q r m =
      T.rec T.squash₁ (λ s → transport (λ i → Br.Bracket.Member (p i) (s i) (r i) x) m)
        (Iso.fun ST.PathIdTrunc₀Iso q)

module For (σ : S 14 →∙ S 7) (ν : S 6 →∙ S 3) where
  module M = NuStarMirror.For σ ν
  open M using (module Target; a; b; c; F; D; G; H; E; K)
  U = raise 14 7 38 σ
  W = raise 14 7 45 σ
  Q = W ∘∙ LevelAt.two 58
  R = raise 6 3 56 ν
  f = raise 6 3 11 ν
  g = raise 14 7 10 σ
  s = raise 14 7 17 σ
  neg = -Π (LevelAt.two 23)
  module Low = Br.Bracket f (g ∘∙ neg) s
  module High = TodaIndeterminacy.Spheres U Q R
  private
    module A = StableTodaLift.Raise F D G
    module B = StableTodaLift.Raise f (g ∘∙ neg) s
    module C = GroupStr (snd (π'Gr 59 (S 52)))
    module L = GroupStr (snd (π'Gr 35 (S 28)))
    module J = GroupStr (snd (π'Gr 24 (S 17)))
    hi = iterate 39 32 20
    lo = iterate 24 17 11
    post = π'∘∙Hom 24 g

    abstract
      first : raise 32 25 20 F ≡ U
      first = cong (raise 32 25 20)
        (sym (I.Maps.unpack 32 25 (raise 14 7 18 σ) F (I.combine 14 7 1 17 σ)))
        ∙ sym (I.Maps.unpack 52 45 U (raise 32 25 20 (raise 14 7 18 σ)) (I.combine 14 7 18 20 σ))

      last : raise 42 39 20 G ≡ R
      last = cong (raise 42 39 20)
        (sym (I.Maps.unpack 42 39 (raise 6 3 36 ν) G (I.combine 6 3 1 35 ν)))
        ∙ sym (I.Maps.unpack 62 59 R (raise 42 39 20 (raise 6 3 36 ν)) (I.combine 6 3 36 20 ν))

      sigma : fst hi ∣ M.m ∣₂ ≡ ∣ W ∣₂
      sigma = on-map 39 32 20 M.m ∙ cong ∣_∣₂ (cong (raise 39 32 20)
        (sym (I.Maps.unpack 39 32 (raise 14 7 25 σ) M.m (I.combine 14 7 2 23 σ)))
        ∙ sym (I.Maps.unpack 59 52 W (raise 39 32 20 (raise 14 7 25 σ)) (I.combine 14 7 25 20 σ)))

      middle : ∣ raise 39 32 20 D ∣₂ ≡ ∣ Q ∣₂
      middle = sym (on-map 39 32 20 D) ∙ pres· (snd hi) ∣ M.m ∣₂ ∣ M.m ∣₂
        ∙ cong₂ C._·_ sigma sigma ∙ cong ∣_∣₂ (sym (LevelAt.double 58 W))

      outer-left : raise 17 14 11 f ≡ H
      outer-left = I.Maps.unpack 28 25 (raise 17 14 11 f) H
        (sym (I.combine 6 3 11 11 ν) ∙ I.combine 6 3 1 21 ν)

      outer-right : raise 31 24 11 s ≡ K
      outer-right = I.Maps.unpack 42 35 (raise 31 24 11 s) K
        (sym (I.combine 14 7 17 11 σ) ∙ I.combine 14 7 1 27 σ)

      second : fst lo ∣ g ∣₂ ≡ ∣ M.l ∣₂
      second = on-map 24 17 11 g ∙ cong ∣_∣₂ (I.Maps.unpack 35 28 (raise 24 17 11 g) M.l
        (sym (I.combine 14 7 10 11 σ) ∙ I.combine 14 7 2 19 σ))

      sign : ∣ raise 24 17 11 (g ∘∙ neg) ∣₂ ≡ ∣ E ∣₂
      sign = sym (on-map 24 17 11 (g ∘∙ neg))
        ∙ cong (fst lo) (presinv (snd post) ∣ LevelAt.two 23 ∣₂
            ∙ cong J.inv (cong ∣_∣₂ (LevelAt.double 23 g)))
        ∙ presinv (snd lo) ∣ ∙Π g g ∣₂
        ∙ cong L.inv (pres· (snd lo) ∣ g ∣₂ ∣ g ∣₂ ∙ cong₂ L._·_ second second)

  abstract
    forward : (x : fst Y) → Target.L.Member x → High.Triple.InBracket (fst up x)
    forward x m = transport (sym (High.agree (fst up x)))
      (move {62} {59} {52} {45} {raise 32 25 20 F} {U} {raise 39 32 20 D} {Q}
        {raise 42 39 20 G} {R} {fst up x} first middle last (A.even 10 x m))

    reversed : (x : fst X) → Low.Member x → Target.R.Member (V.inv (fst down x))
    reversed x m = move {42} {35} {28} {25} {raise 17 14 11 f} {H} {raise 24 17 11 (g ∘∙ neg)}
      {E} {raise 31 24 11 s} {K} {V.inv (fst down x)} outer-left sign outer-right (B.odd 5 x m)
