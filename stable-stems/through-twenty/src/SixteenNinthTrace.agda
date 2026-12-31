{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenNinthTrace where

-- The octonionic coordinate of a desuspension and the projection
-- to π₂₇(S¹¹) together classify π₂₅(S⁹). To separate them, move
-- an octonionic product through the ninth stem. Its stable value
-- is then achieved by a class already suspended twice from S⁷.

private module FiniteJointChart where
  -- For two quotients whose orders multiply to the size of the
  -- source, it suffices to move a section of the first quotient into
  -- the kernel of the second, retaining every first coordinate.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Equiv using (_≃_)
  open import Cubical.Data.Sigma using (≡-×; _×_)
  open import Cubical.Data.FinSet.Base using (isFinSet)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.DirProd using (DirProd)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; invGroupEquiv)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  import FiniteSurjectionEquiv
  open IsGroupHom

  module At {G B D : Group₀} (p : GroupHom G B) (q : GroupHom G D)
      (onto : isSurjective q) (i : GroupHom B G) (s : (x : fst B) → fst p (fst i x) ≡ x)
      (move : (x : fst B) → T.∥ Σ[ t ∈ fst G ] isInKer p t × (fst q t ≡ fst q (fst i x)) ∥₁)
      where
    private
      module A = GroupStr (snd G)
      module V = GroupStr (snd B)
      module W = GroupStr (snd D)
    read : GroupHom G (DirProd B D)
    read = (λ x → fst p x , fst q x) , makeIsGroupHom
      (λ x y → ≡-× (pres· (snd p) x y) (pres· (snd q) x y))

    abstract
      surject : isSurjective read
      surject (x , y) = T.rec T.squash₁ (λ { (v , t) → correct v t }) (onto y)
        where
        correct : (v : fst G) → fst q v ≡ y → isInIm read (x , y)
        correct v t =
          let u = x V.· V.inv (fst p v)
              w = fst i u
          in T.map (λ { (z , a , b) → (w A.· A.inv z) A.· v , ≡-×
            (pres· (snd p) _ v ∙ cong (V._· fst p v) (pres· (snd p) w (A.inv z)
              ∙ cong₂ V._·_ (s u) (presinv (snd p) z ∙ cong V.inv a ∙ GroupTheory.inv1g B) ∙ V.·IdR u)
              ∙ sym (V.·Assoc _ _ _) ∙ cong (x V.·_) (V.·InvL _) ∙ V.·IdR x)
            (pres· (snd q) _ v ∙ cong₂ W._·_ (pres· (snd q) w (A.inv z)
              ∙ cong (fst q w W.·_) (presinv (snd q) z ∙ cong W.inv b) ∙ W.·InvR _) t ∙ W.·IdL y) })
            (move u)

    module Sized (size : isFinSet (fst G)) (e : fst G ≃ fst (DirProd B D)) where
      private module Check = FiniteSurjectionEquiv.At size A.is-set (GroupStr.is-set (snd (DirProd B D))) e (fst read) surject
      forward : GroupEquiv G (DirProd B D)
      forward = (fst read , Check.equiv) , snd read

      chart : GroupEquiv (DirProd B D) G
      chart = invGroupEquiv forward

private module NinthSuspensionCover where
  -- The marked coordinates that survive from S⁶ already cover
  -- the whole ninth stable stem, independently of the choice of μ.
  open import Cubical.Foundations.Prelude hiding (lift)
  open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
  open import Cubical.Data.Nat.Base using (ℕ)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import MuClassification using (Candidate; exists)
  open import StableStems.Range using (module Stem)
  open import SuspensionComposition using (iterate)
  open import SixClassification using (at-six; P)
  open import SevenFibre using (E₆)
  open import HopfCoordinates using (from-six)
  open import NineQuotient using (at-eleven; survived)
  import StableIterate

  E = iterate 15 6 4
  private
    module Through (e : fst P ≃ fst (Stem.G 9 0)) where
      abstract
        hit : ((x : fst P) → isInIm E (fst e x)) → isSurjective E
        hit h y = subst (isInIm E) (secEq e y) (h (invEq e y))
    module With (c : Candidate) where
      abstract
        lift : (x : fst P) → isInIm E (fst (fst (at-eleven c)) x)
        lift x = T.∣ fst E₆ (fst (fst (at-six c)) x) , cong (fst (iterate 17 8 2)) (sym (from-six c x))
            ∙ sym (survived c x) ∣₁

  abstract
    base : isSurjective E
    base y = T.rec T.squash₁ (λ c → Through.hit (fst (at-eleven c)) (With.lift c) y) exists

    onto : (k : ℕ) → isSurjective (compGroupHom E (iterate 19 10 k))
    onto k y = T.rec T.squash₁ (λ { (v , t) → T.map
      (λ { (x , q) → x , cong (fst (iterate 19 10 k)) q ∙ t }) (base v) })
      (StableIterate.At.onto 19 10 0 refl k y)

private module SixteenSigmaInterchange where
  -- The two orders of composition differ by a sign. After stabilizing,
  -- an octonionic product on S⁸ can therefore be realized by a right
  -- product on S⁷, provided the ninth stem is already hit there.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom; -π')
  open import SuspensionComposition using (iterate; raise; module Post; module Along)
  open import ReadSuspensions using (on-map)
  open import JoinInterchange using (normalize-many)
  import IndexedSuspensions as I
  open import SuspensionThrough using (split)
  import GradedInterchange as Sign
  open ST using (∣_∣₂)

  module At (f : S₊∙ 15 →∙ S₊∙ 8) where
    private
      u = raise 14 7 2 f
      module Swap (g : S₊∙ 16 →∙ S₊∙ 7) = Sign.Square.Raised 16 9 15 6 u g refl refl refl refl
        (fst (Along.ordinary 16 9 16 u)) (fst (Along.ordinary 16 9 7 u)) refl refl
        (normalize-many 16 9 17 u) (normalize-many 16 9 8 u)

    post = π'∘∙Hom 23 f
    pre = raise 14 7 8 f
    e = iterate 15 6 8
    rise = iterate 23 7 10
    up = iterate 22 6 11

    abstract
      swap : (g : S₊∙ 16 →∙ S₊∙ 7) →
        fst up ∣ g ∘∙ pre ∣₂ ≡ -π' 33 (fst rise (fst post (fst e ∣ g ∣₂)))
      swap g = Post.natural 22 15 6 g 11 ∣ pre ∣₂
        ∙ cong (fst (π'∘∙Hom 33 (raise 15 6 11 g))) (on-map 22 15 11 pre
          ∙ cong ∣_∣₂ (sym (I.Maps.unpack 33 26 _ _ (I.combine 14 7 8 11 f))
          ∙ I.Maps.unpack 33 26 _ _ (I.combine 14 7 2 17 f)))
        ∙ Swap.negative-sign g 310 refl
        ∙ cong (-π' 33) (cong (λ h → fst (π'∘∙Hom 33 h) ∣ raise 15 6 18 g ∣₂)
            (sym (I.Maps.unpack 24 17 _ _ (I.combine 14 7 2 8 f)))
          ∙ cong (fst (π'∘∙Hom 33 (raise 14 7 10 f))) (sym (on-map 15 6 18 g)
            ∙ I.Classes.unpack 33 24 _ _ (split 15 6 8 10 ∣ g ∣₂))
          ∙ sym (Post.natural 23 14 7 f 10 (fst e ∣ g ∣₂)))

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; invEq; secEq; retEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma using (_×_; ≡-×)
open import Cubical.Data.SumFin.Properties using (SumFin≃Fin)
import Cubical.Data.Sum as Sum
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StableStems.Range using (module Stem)
open import ChosenCharts using (C; P; _⊕_; module All)
open import RimProjection using (complete)
open import BS3OctonionicProjection using (projection)
open import SuspensionComposition using (iterate)
open import SixteenEighthPassage using (A₉; A₈; E₈; kernel; onto)
open import SixteenNineSize using (ninth-exponent)
open import SixteenEleven using (module Line; twenty-seven-eleven)
open import SixteenMiddle using (sixteen-elements; twenty-five-nine; projects; base; Four)
open import SixteenLowerPassage using (A₁₁; E₁₁; E₁₂)
import SixteenLowerPassage as Lower
import SixteenEleven
open import SixteenNineExact using (E₉; E₁₀)
import SixteenCanonicalLine

import OctonionicTrace
import OctonionicSplitting

open ST using (∣_∣₂)
open IsGroupHom

module O = OctonionicTrace.At 22
module H = O.Test.Along.Onto idGroupHom ninth-exponent
  (λ x → T.∣ invEq (fst (Stem.step 9 3)) x , secEq (fst (Stem.step 9 3)) x ∣₁) kernel onto

up = compGroupHom E₉ E₁₀
E² = iterate 22 6 2
rise = iterate 26 10 7
A₇ = π'Gr 22 (S₊∙ 7)
private
  module B = GroupStr (snd A₈)
  module X = GroupStr (snd A₉)
  module T₀ = GroupStr (snd (Stem.G 16 0))
  module Swap = SixteenSigmaInterchange.At projection
  p = π'∘∙Hom 23 projection
  e = OctonionicSplitting.splitting 22

abstract
  invisible : (x : fst A₇) → isInKer H.hom (fst E² x)
  invisible x = H.triangle (fst O.E₇ x) ∙ cong (fst O.trace)
    (sym (OctonionicSplitting.formula 22 (1π' 24) x
      ∙ cong (B._· fst O.E₇ x) (pres1 (snd p)) ∙ B.·IdL _))
    ∙ cong fst (retEq (fst e) (1π' 24 , x))

  reflects : isInjective rise
  reflects x t = SixteenEleven.mono x (Lower.mono (fst E₁₁ x)
    (SixteenCanonicalLine.mono (fst E₁₂ (fst E₁₁ x)) t))

  base-hit : isInIm up Line.generator
  base-hit = T.∣ fst (fst twenty-five-nine) base , projects ∣₁

  covers : isSurjective up
  covers y = Sum.rec
    (λ t → T.∣ X.1g , pres1 (snd up) ∙ sym t ∣₁)
    (λ t → subst (isInIm up) (sym t) base-hit) (Line.cases y)

private
  Moves : fst O.U → Type₀
  Moves y = T.∥ Σ[ t ∈ fst A₉ ] isInKer H.hom t × (fst up t ≡ fst up (fst O.put₉ y)) ∥₁

  abstract
    right : (x : π' 16 (S₊∙ 7)) → Moves (fst Swap.e x)
    right = ST.elim (λ _ → isProp→isSet T.squash₁) λ g →
      let z = ∣ g ∘∙ Swap.pre ∣₂
          t = fst E² z
      in T.∣ X.inv t , presinv (snd H.hom) t ∙ cong (GroupStr.inv (snd O.U)) (invisible z)
          ∙ GroupTheory.inv1g O.U ,
        isInjective→isMono rise reflects {x = fst up (X.inv t)} {y = fst up (fst O.put₉ (fst Swap.e ∣ g ∣₂))} (presinv (snd (compGroupHom up rise)) t
          ∙ cong T₀.inv (Swap.swap g) ∙ GroupTheory.invInv (Stem.G 16 0) (fst Swap.rise (fst Swap.post (fst Swap.e ∣ g ∣₂)))) ∣₁

    move : (x : fst O.U) → Moves x
    move x = T.rec T.squash₁ (λ { (v , t) → subst Moves t (right v) }) (NinthSuspensionCover.onto 4 x)

  module M = FiniteJointChart.At H.hom up covers O.put₉ H.section move
  reassociate : fst Four ≃ fst (P ⊕ C 2)
  reassociate = isoToEquiv (iso (λ { (((a , b) , c) , d) → (a , b , c) , d })
    (λ { ((a , b , c) , d) → ((a , b) , c) , d }) (λ _ → refl) (λ _ → refl))
  targets = GroupEquivDirProd (All.nine complete 4) twenty-seven-eleven
  size = compEquiv (invEquiv (fst twenty-five-nine)) (compEquiv reassociate (fst targets))
  module R = M.Sized (16 , T.∣ invEquiv (compEquiv (SumFin≃Fin 16) sixteen-elements) ∣₁) size

chart : GroupEquiv (P ⊕ C 2) A₉
chart = compGroupEquiv targets R.chart

abstract
  coordinates : (x : fst P) (y : fst (C 2)) →
    fst M.read (fst (fst chart) (x , y)) ≡ fst (fst targets) (x , y)
  coordinates x y = secEq (fst R.forward) (fst (fst targets) (x , y))

  kernel-test : (x : fst A₉) → isInKer H.hom x → isInKer up x → x ≡ 1π' 25
  kernel-test x h t = sym (retEq (fst R.forward) x)
    ∙ cong (invEq (fst R.forward)) (≡-× h t ∙ sym (pres1 (snd R.forward))) ∙ retEq (fst R.forward) _
