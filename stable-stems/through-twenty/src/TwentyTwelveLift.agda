{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentyTwelveLift where

-- Select an H₁₂-preimage by factoring the bottom James boundary.
-- Subtract its stable part and multiply by three. This removes both
-- track ambiguities without changing the ninth-stem projection.

private module TripleProjection where
  -- Project off a prescribed summand and kill every class of order three.
  -- Every binary-valued invariant that ignores the summand is preserved.

  open import Cubical.Foundations.Prelude
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Morphisms

  private module ReturnKernel where
    -- Subtracting the image of a prescribed section projects onto the
    -- kernel. Any second projection annihilating the section is preserved.
    open import Cubical.Algebra.Group.MorphismProperties
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
    open import Cubical.Algebra.AbGroup.Properties using (module AbGroupTheory)
    open import StemSeven.TorsionTransfer using (Comm)
    open IsGroupHom

    module Along {A B : Group₀} (c : Comm A)
      (p : GroupHom A B) (s : GroupHom B A) (back : (b : fst B) → fst p (fst s b) ≡ b) where
      private
        module G = GroupStr (snd A)
        module V = GroupStr (snd B)
        module C = AbGroupTheory (Group→AbGroup A c) using (comm-4)
        r = compGroupHom p s

      cut : GroupHom A A
      fst cut x = x G.· G.inv (fst r x)
      snd cut = makeIsGroupHom λ x y → cong ((x G.· y) G.·_)
        (cong G.inv (pres· (snd r) x y) ∙ GroupTheory.invDistr A _ _ ∙ c _ _)
        ∙ C.comm-4 x y (G.inv (fst r x)) (G.inv (fst r y))

      abstract
        zero : (x : fst A) → isInKer p (fst cut x)
        zero x = pres· (snd p) x _ ∙ cong (fst p x V.·_)
          (presinv (snd p) (fst r x) ∙ cong V.inv (back (fst p x))) ∙ V.·InvR _

        kill : (x : fst A) → fst r x ≡ x → isInKer cut x
        kill x t = cong (λ z → x G.· G.inv z) t ∙ G.·InvR _

        read : {Z : Group₀} (f : GroupHom A Z) (off : (b : fst B) → isInKer f (fst s b))
          (x : fst A) → fst f (fst cut x) ≡ fst f x
        read {Z} f off x = pres· (snd f) x _ ∙ cong (fst f x K.·_)
          (presinv (snd f) _ ∙ cong K.inv (off (fst p x)) ∙ GroupTheory.inv1g Z) ∙ K.·IdR _
          where module K = GroupStr (snd Z)

  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemSeven.TorsionTransfer using (Comm; module Torsion)
  open import ThreeByThree using (send; Period)

  open IsGroupHom

  module Along {A X B : Group₀} (c : Comm A)
    (p : GroupHom A X) (s : GroupHom X A) (back : (b : fst X) → fst p (fst s b) ≡ b)
    (f : GroupHom A B) (ann : (b : fst X) → isInKer f (fst s b))
    (square : (b : fst B) → Period 2 B b) where
    private
      module V = GroupStr (snd B)
      module R = ReturnKernel.Along c p s back using (cut; kill; read; zero)
      t = Torsion.scale A c 3
    test = compGroupHom R.cut t

    abstract
      keep : (x : fst A) → fst f (fst test x) ≡ fst f x
      keep x = homPresℤ· f (fst R.cut x) (pos 3)
        ∙ cong (pos 3 ℤ[ B ]·_) (R.read f ann x)
        ∙ cong (fst f x V.·_) (square (fst f x)) ∙ V.·IdR _

      zero : (x : fst A) → isInKer p (fst test x)
      zero x = homPresℤ· p (fst R.cut x) (pos 3)
        ∙ cong (pos 3 ℤ[ X ]·_) (R.zero x) ∙ rUnitℤ· X _

      kill : (x : fst A) → Period 3 A x → isInKer test x
      kill = send {n = 3} R.cut

      off : (x : fst A) → fst s (fst p x) ≡ x → isInKer test x
      off x r = cong (fst t) (R.kill x r) ∙ pres1 (snd t)

private module TwentyTwelveLeft where
  -- The first-track ambiguity is strictly smaller than the full Toda
  -- indeterminacy. It lies in ker H₁₂, hence already suspends from S¹¹.
  -- All of π₂₂(S¹¹) then desuspends twice more.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInKer)
  open import Cubical.Homotopy.Group.Base using (π'Gr)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
  open import SuspensionComposition using (iterate; raise; module Post)
  open import ElevenLetterFibre using (James; Agreement; module L)
  open import ZetaDescent using (onto-nine-eleven)
  import ElevenLetterFibre
  open ST using (∣_∣₂)

  private
    A = π'Gr 31 (S₊∙ 12)
    E = suspMapπ'Hom {A = S₊∙ 11} 21
    rise = iterate 28 8 3

  module On (h : James) (a : Agreement h) (test : GroupHom A A)
    (off : (v : fst (π'Gr 28 (S₊∙ 9))) → isInKer test (fst rise v)) where
    private
      module J = ElevenLetterFibre.On h a using (module RangeOf; j)
      module Exact = L.Degree h J.j (λ _ → refl) 21 (J.RangeOf.comparison 20 19 refl) using (exact)

    module For (d : S₊∙ 29 →∙ S₊∙ 20) where
      target = raise 28 19 3 d
      private
        post : fst (π'Gr 22 (S₊∙ 12)) → fst A
        post = ST.map (_∘∙ target)
        abstract
          image : (v : fst (π'Gr 19 (S₊∙ 9))) →
            isInKer test (post (fst (iterate 19 8 3) v))
          image = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
            cong (fst test) (sym (Post.natural 28 19 8 f 3 ∣ d ∣₂)) ∙ off ∣ f ∘∙ d ∣₂

      abstract
        low : (b : S₊∙ 23 →∙ S₊∙ 12) → isInKer (L.H h 21) ∣ b ∣₂ →
          isInKer test ∣ b ∘∙ target ∣₂
        low b p = T.rec (ST.squash₂ _ _) (λ { (y , r) → T.rec (ST.squash₂ _ _)
          (λ { (v , q) → cong (fst test) (cong post (sym r ∙ cong (fst E) (sym q)))
            ∙ image v }) (onto-nine-eleven y) }) (Exact.exact ∣ b ∣₂ p)

open import Cubical.Foundations.Prelude hiding (lift; Lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
open import Cubical.Foundations.HLevels using (isSetΣSndProp; isProp×)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import StemSeven.Cyclic120 using (module Chart)
open import SuspensionComposition using (iterate)
open import ThreeByThree using (Period)
open import ElevenLetterFibre using (James; Agreement)
import ChosenElevenLetters as Selected
import NormalizedSection
open import TwentyRimBound using (A; c)
open import ChosenCharts using (C; K)
open import PeriodCharts using (along; both; period)
import ChosenNinthCube as N
open import TwentyStableReturn using (st₁₂; s₁₁; s₁₂; section₁₂; recovers)
open import TwentyBoundaryFactor using (g; module Q; module Given)
import TwentyElevenTransfer

import TwelfthStable
import ThirteenComplete
import StableIterate
open ST using (∣_∣₂)

B = π'Gr 31 (S₊∙ 23)

abstract
  square : (u : fst B) → Period 2 B u
  square = along 2 (N.at 12) (both {C 2} {K} 2 (period 1 1) (both 2 (period 1 1) (period 1 1)))

private
  abstract
    square′ : (v : fst (π'Gr 29 (S₊∙ 21))) → Period 2 (π'Gr 29 (S₊∙ 21)) v
    square′ = along 2 (N.at 10) (both {C 2} {K} 2 (period 1 1) (both 2 (period 1 1) (period 1 1)))

module On (h : James) (agreement : Agreement h) where
  module Hopf = TwentyElevenTransfer.On h agreement
  H = Hopf.H₁₂
  Lift : fst B → Type₀
  Lift u = Σ[ x ∈ fst (A 12) ] (fst H x ≡ u) × isInKer st₁₂ x × Period 2 (A 12) x

  private
    module Cut = TripleProjection.Along (c 12) st₁₂ s₁₂ section₁₂ H
      (λ x → Hopf.annihilate (fst s₁₁ x)) square using (keep; kill; off; test; zero)
    module Left = TwentyTwelveLeft.On h agreement Cut.test (λ v → Cut.off _ (recovers v))
      using (module For)
    D = π'Gr 28 (S₊∙ 20)
    W = π'Gr 30 (S₊∙ 18)
    F = Given.chosen h agreement
    module Track = Q.On h (fst F) g using (module Over)
    e : fst D ≃ fst B
    e = fst (iterate 28 19 3) , StableIterate.At.stable 28 19 9 refl 3

    abstract
      bound : (w : fst W) → Period 3 W w
      bound = Chart.period 2 W (ThirteenComplete.stable 3)

    module At (d : S₊∙ 29 →∙ S₊∙ 20) where
      α = suspMap 28 d
      module U = Track.Over.By α Cut.test Cut.keep 3 bound Cut.kill (Left.For.low d)
        using (module Given)
      module V = U.Given (snd F) (isContr→isProp (TwelfthStable.stable 4) _ _)
        using (normalized; period; projection; value)

      abstract
        selected : Lift (fst e ∣ d ∣₂)
        selected = V.value , V.projection ,
          V.normalized (isInKer st₁₂) (λ _ → ST.squash₂ _ _) Cut.zero , V.period 2 (square′ ∣ α ∣₂)

    abstract
      from : (v : fst D) → Lift (fst e v)
      from = ST.elim (λ _ → isSetΣSndProp ST.squash₂
        (λ _ → isProp× (ST.squash₂ _ _) (isProp× (ST.squash₂ _ _) (ST.squash₂ _ _)))) At.selected

  abstract
    chosen : (u : fst B) → Lift u
    chosen u = subst Lift (secEq e u) (from (invEq e u))

    lift : (u : fst B) → Σ[ x ∈ fst (A 12) ] (fst H x ≡ u) × isInKer st₁₂ x
    lift u = fst (chosen u) , fst (snd (chosen u)) , fst (snd (snd (chosen u)))

    order : (u : fst B) → Period 2 (A 12) (fst (lift u))
    order u = snd (snd (snd (chosen u)))

  open NormalizedSection.Along.With (c 12) H st₁₂ 0 (N.at 12) lift order public
    using (section; read; zero)

open On Selected.h Selected.agreement public
