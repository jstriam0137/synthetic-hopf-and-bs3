{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentyMooreBracket where

-- The switch on the mod-two Moore space computes twice the
-- suspended Toda value. The sign is absorbed into the chosen lift
-- on S⁹, so that the resulting class on S¹⁰ is literally 2Ey.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
import HigherStems.Toda as Toda

private module TodaFactorSlide where
  -- A factorisation of a scalar multiple of the right-hand entry
  -- lets us slide that factor into the middle entry. This inclusion
  -- works with arbitrary intermediate spaces and no stable-range bound.
  open import Cubical.Data.Nat.Base using (ℕ; suc)
  open import Cubical.Homotopy.Group.Base using (π'Gr)
  open import HigherStems.ScalarComposition using (degree; source-degree)
  open import HigherStems.SuspendedDegree using (ordinary-source-degree)
  import HigherStems.TodaNaturality as Natural
  import TodaLifting
  open ST using (∣_∣₂)

  module At {n : ℕ} {L B C D : Pointed₀}
    (f : C →∙ D) (g : B →∙ C) (h : S₊∙ (suc n) →∙ B)
    (s : L →∙ B) (v : S₊∙ (suc n) →∙ L) (k : ℕ) where
    module X = Toda.Bracket f g h using (Classes; Member)
    module Y = Toda.Bracket f (g ∘∙ s) v using (Member)
    G = π'Gr (suc n) D
    private
      d = degree n k
      module P = Natural.Pre f g h d using (class-map; member)
      module A = Natural.SameRightClass f g (h ∘∙ d) (s ∘∙ v) using (member)
      module R = TodaLifting.Right f g s v using (member)
      abstract
        scalar : (x : fst G) → P.class-map x ≡ pos k ℤ[ G ]· x
        scalar = ST.elim (λ _ → ST.isSetPathImplicit) (ordinary-source-degree n k)

    abstract
      member : pos k ℤ[ π'Gr n B ]· ∣ h ∣₂ ≡ ∣ s ∘∙ v ∣₂ →
        (x : X.Classes) → X.Member x → Y.Member (pos k ℤ[ G ]· x)
      member p x m = subst Y.Member (scalar x)
        (R.member (P.class-map x)
          (A.member (source-degree n k h ∙ p) (P.class-map x) (P.member x m)))

  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
  open import LowMooreAdjoint using (S; s; composition)
  import TodaSuspension
  import TodaCongruence
  import StemSeven.EtaPre as Pre

  -- For a Moore-space terminal entry the factorisation is typically
  -- available one suspension up. Record the sign of that suspension.
  module Suspended {n l c d : ℕ} {B : Pointed₀}
    (f : S₊∙ (suc c) →∙ S₊∙ (suc d)) (g : B →∙ S₊∙ (suc c))
    (h : S₊∙ (suc n) →∙ B) (i : S₊∙ (suc l) →∙ B)
    (z : S₊∙ (suc l) →∙ S₊∙ (suc c))
    (v : S₊∙ (suc (suc n)) →∙ S₊∙ (suc (suc l))) (k : ℕ) where
    module A = At (s f) (s g) (s h) (s i) v k using (G; member)
    module T = TodaSuspension.OnSphere f g h using (E; member)
    module X = Toda.Bracket f g h using (Classes; Member)
    module Y = Toda.Bracket (suspMap c f) (suspMap l z) v using (Member)
    private
      module C = TodaCongruence.At (s f) (suspMap c f)
        (s g ∘∙ s i) (suspMap l z) v v using (respects)
      module G = GroupStr (snd A.G)

    abstract
      member : ∣ g ∘∙ i ∣₂ ≡ ∣ z ∣₂ →
        pos k ℤ[ π'Gr (suc n) (S B) ]· ∣ s h ∣₂ ≡ ∣ s i ∘∙ v ∣₂ →
        (x : X.Classes) → X.Member x →
        Y.Member (pos k ℤ[ A.G ]· G.inv (fst T.E x))
      member p q x m = C.respects (cong ∣_∣₂ (Pre.With.to-normal f))
        (sym (cong ∣_∣₂ (composition g i))
          ∙ cong (ST.map s) p ∙ cong ∣_∣₂ (Pre.With.to-normal z))
        refl _ (A.member q _ (T.member x m))

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective)
open import StableStems.Range using (module Stem)
open import SuspendedEtaChain using (η₃)
open import SuspendedCofiber using (module Adjunction)
open import LowMooreAdjoint using (S; s; composition)
open import TwentyMooreEntries
import MooreUnitPair as P
import StemSeven.EtaPre as Pre

open ST using (∣_∣₂)
open IsGroupHom
open Adjunction

private η = Stem.suspend 1 η₃
η₁₄ = η 11

C = π'Gr 28 (S M)
Switch = (h : Lifted) →
  pos 2 ℤ[ C ]· ∣ s h ∣₂ ≡ ∣ s (up∙ 2 P.switch ∘∙ h) ∣₂

E = suspMapπ'Hom {A = S₊∙ 9} 28
W = π'Gr 28 (S₊∙ 9)
V = π'Gr 29 (S₊∙ 10)
A₁₄ = π'Gr 28 (S₊∙ 14)
terminal : fst A → fst A₁₄
terminal x = fst (π'∘∙Hom 28 η₁₄) (fst (suspMapπ'Hom {A = S₊∙ 14} 27) (E⁴ x))

private
  module W₀ = GroupStr (snd W)
  abstract
    shift : up∙ 3 (η 8) ≡ η₁₄
    shift = cong (up∙ 2) (Pre.With.to-normal (η 8)) ∙ cong s (Pre.With.to-normal (η 9))
      ∙ Pre.With.to-normal (η 10)

    switch : (h : Lifted) → s (up∙ 2 P.switch ∘∙ h) ≡ s i ∘∙ (η₁₄ ∘∙ s (q ∘∙ h))
    switch h = composition (up∙ 2 P.switch) h
      ∙ cong (_∘∙ s h) (up∙-composition 3 (P.bottom ∘∙ η 8) P.top
        ∙ cong (_∘∙ up∙ 3 P.top) (up∙-composition 3 P.bottom (η 8) ∙ cong (s i ∘∙_) shift))
      ∙ ∘∙-assoc (s i ∘∙ η₁₄) (s q) (s h)
      ∙ cong ((s i ∘∙ η₁₄) ∘∙_) (sym (composition q h))
      ∙ ∘∙-assoc (s i) η₁₄ (s (q ∘∙ h))

module At (f : S₊∙ 12 →∙ S₊∙ 9) where
  Result : fst A → Type₀
  Result x = T.∥ Σ[ a ∈ (S₊∙ 29 →∙ S₊∙ 14) ] Σ[ y ∈ fst W ]
    (∣ a ∣₂ ≡ terminal x) ×
    Toda.Bracket.Member (suspMap 11 f) (η 10) a (pos 2 ℤ[ V ]· fst E y) ∥₁

  module Given (low : isContr (π' 13 (S₊∙ 9))) (high : isContr (π' 14 (S₊∙ 9)))
    (onto : isSurjective (π'∘∙Hom 27 η₁₂)) (d : Switch) where
    private
      module LiftedAt (α : Ext) (β : Lifted) (r : ∣ α ∘∙ i ∣₂ ≡ ∣ η₁₂ ∣₂)
        (e : ∣ α ∘∙ β ∣₂ ≡ 1π' 28) where
        a = η₁₄ ∘∙ s (q ∘∙ β)
        module Z = Toda.Bracket f α β using (value)
        module D = TodaFactorSlide.Suspended f α β i η₁₂ a 2 using (module Y; member)
        abstract
          take : (x : fst A) → ∣ q ∘∙ β ∣₂ ≡ E⁴ x → Result x
          take x p = T.rec2 T.squash₁ (λ l t →
            let v = Z.value (l , t)
            in T.∣ a , W₀.inv v , proj , subst D.Y.Member
                (sym (cong (pos 2 ℤ[ V ]·_) (presinv (snd E) v)))
                (D.member r (d β ∙ cong ∣_∣₂ (switch β)) v T.∣ (l , t) , refl ∣₁) ∣₁)
            (Iso.fun ST.PathIdTrunc₀Iso (OnSphere.left f low high α))
            (Iso.fun ST.PathIdTrunc₀Iso e)
            where
            proj : ∣ a ∣₂ ≡ terminal x
            proj = cong (fst (π'∘∙Hom 28 η₁₄))
              (cong ∣_∣₂ (Pre.With.to-normal (q ∘∙ β))
                ∙ cong (fst (suspMapπ'Hom {A = S₊∙ 14} 27)) p)

    open import Cubical.Foundations.HLevels using (isPropΠ)
    abstract
      value : (x : fst A) → pos 2 ℤ[ A ]· x ≡ 1π' 24 → Result x
      value = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → T.squash₁)))
        λ u k → T.rec T.squash₁ (λ { (α , β , r , p , e) →
          LiftedAt.take α β r e ∣ u ∣₂ p }) (From.entries u k onto)
