{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenCanonical where

-- The only possible translation in the Toda bracket ⟨225σ,16,9ν⟩
-- is ν̄ν₂. Both axes of the eighth stem have zero product with
-- the third stem, so this bracket has a unique value.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.Data.Sum as Sum
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
import Cubical.HITs.Join as J
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; idGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import StableStems.Range using (module Stem)
open import StableStems.Vanishing using (fourth-stem)
open import StemSeven.Cyclic120 using (module Chart)
open import SuspensionComposition using (iterate; raise; module Post; module Along)
open import JoinInterchange using (module Side; module Compare; suspended; normalize-many)
open import LowProducts using (module StableRight)
open import HopfProducts using (η₁₇)
open import EighthClassification using (eighth-stem; ν̄; ση)
open import EighthStem using (module Cone; i₊)
open import ConeMarked using (Cη₁₀; η₁₀; ν₁₅)
open import Epsilon using (ε; detect)
open import NineProducts using (epsilon)
import LowClassification as Low
import HigherStems.HopfPrimary as Hopf
import StemSeven.EtaPre as Pre
open ST using (∣_∣₂)
open IsGroupHom

-- The join S⁸ * S¹⁵ realizes both orders of the product at the first
-- stable sphere of stem eleven.
module Join where
  open import StemSeven.JamesJoin using (chart; left; natural; natural-left; up)

  module At (f : S₊∙ 8 →∙ S₊∙ 5) (g : S₊∙ 15 →∙ S₊∙ 7) where
    private
      F = J.join→ (fst f) (idfun (S₊ 15))
      G = J.join→ (idfun (S₊ 5)) (fst g)
      H = J.join→ (idfun (S₊ 8)) (fst g)
      K = J.join→ (fst f) (idfun (S₊ 7))
      square : (x : J.join (S₊ 8) (S₊ 15)) → G (F x) ≡ K (H x)
      square (J.inl x) = refl
      square (J.inr y) = refl
      square (J.push x y i) = refl

      u = chart 15 (S₊ 8)
      v = left 5 (S₊ 7)
      a = Along.ordinary 7 4 16 f
      b = Along.ordinary 14 6 6 g
      c = Along.ordinary 14 6 9 g
      d = Along.ordinary 7 4 8 f

      module First = Side 22 19 11 F G (fst a) (fst b)
        (suspended 22 19 (up 15 (fst f))) (suspended 19 11 (up 5 (fst g)))
        u (chart 15 (S₊ 5)) (left 5 (S₊ 15)) v (natural 15 (fst f)) (natural-left 5 (fst g))
      module Second = Side 22 14 11 H K (fst c) (fst d)
        (suspended 22 14 (up 8 (fst g))) (suspended 14 11 (up 7 (fst f)))
        (left 8 (S₊ 15)) (left 8 (S₊ 7)) (chart 7 (S₊ 8)) (chart 7 (S₊ 5))
        (natural-left 8 (fst g)) (natural 7 (fst f))
      module Check = Compare 22 10 (G ∘ F) (K ∘ H) u v (b ∘∙ a) (d ∘∙ c)
      A = π'Gr 23 (S₊∙ 13)
      module V = GroupStr (snd A)

    x = ∣ raise 14 6 6 g ∘∙ raise 7 4 16 f ∣₂
    y = ∣ raise 7 4 8 f ∘∙ raise 14 6 9 g ∣₂

    abstract
      interchange : y ≡ 1π' 24 → x ≡ 1π' 24
      interchange z = T.rec (V.is-set _ _) (λ
          { (inl p) → sym l ∙ p ∙ r ∙ z
          ; (inr p) → sym l ∙ p ∙ cong V.inv (r ∙ z) ∙ GroupTheory.inv1g A })
        (Check.compare square (First.read u v) (Second.read u v))
        where
        l : ∣ b ∘∙ a ∣₂ ≡ x
        l = cong ∣_∣₂ (cong₂ _∘∙_ (normalize-many 14 6 6 g) (normalize-many 7 4 16 f))
        r : ∣ d ∘∙ c ∣₂ ≡ y
        r = cong ∣_∣₂ (cong₂ _∘∙_ (normalize-many 7 4 8 f) (normalize-many 14 6 9 g))

-- Every map S¹⁰ → S⁷ extends across Cη₁₀ by the vanishing fourth
-- stem. Under such an extension the class iε = 2Vν factors through
-- a double in the eighth stem. Six suspensions kill this double.
module Left where
  private
    module A = PointedArrow η₁₀
    module C = Chart 1 (ℤGroup/ 2) idGroupEquiv
    e = eighth-stem 3
    B = Stem.G 8 3
    G = Stem.G 11 0
    up = iterate 17 6 6
    by-nu = StableRight.precompose 3 16 (raise 17 14 6 ν₁₅) (S₊∙ 13)

    abstract
      twice : (x : fst B) → pos 2 ℤ[ B ]· x ≡ 1π' 21
      twice x = let i , j = invEq (fst e) x in
        cong (pos 2 ℤ[ B ]·_) (sym (secEq (fst e) x))
        ∙ sym (homPresℤ· (GroupEquiv→GroupHom e) (i , j) (pos 2))
        ∙ cong (fst (fst e)) (λ t → C.period i t , C.period j t)
        ∙ pres1 (snd e)

      factor : (u : S₊∙ 15 →∙ S₊∙ 7) →
        pos 2 ℤ[ G ]· fst up ∣ u ∘∙ ν₁₅ ∣₂ ≡ 1π' 24
      factor u = cong (pos 2 ℤ[ G ]·_) (Post.natural 17 14 6 u 6 ∣ ν₁₅ ∣₂)
        ∙ sym (homPresℤ· by-nu ∣ raise 14 6 6 u ∣₂ (pos 2))
        ∙ cong (fst by-nu) (twice ∣ raise 14 6 6 u ∣₂) ∙ pres1 (snd by-nu)

    module Extend (f : S₊∙ 10 →∙ S₊∙ 7) (p : f ∘∙ η₁₀ ≡ const∙ _ _) where
      D = A.specified-extension f p
      post = π'∘∙Hom 17 D

      abstract
        restrict : (x : π' 18 (S₊∙ 10)) → fst post (fst i₊ x) ≡ fst (π'∘∙Hom 17 f) x
        restrict = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
          cong ∣_∣₂ (sym (∘∙-assoc D A.quotient u) ∙ cong (_∘∙ u) (A.specified-extension-codomain f p))

        kills : (x : π' 15 Cη₁₀) →
          pos 2 ℤ[ G ]· fst up (fst post (ST.map (_∘∙ ν₁₅) x)) ≡ 1π' 24
        kills = ST.elim (λ _ → ST.isSetPathImplicit) λ v →
          cong (pos 2 ℤ[ G ]·_) (cong (fst up) (cong ∣_∣₂ (sym (∘∙-assoc D v ν₁₅))))
          ∙ factor (D ∘∙ v)

        zero : fst up (fst (π'∘∙Hom 17 f) ε) ≡ 1π' 24
        zero = cong (fst up) (sym (restrict ε) ∙ cong (fst post) detect
            ∙ homPresℤ· post Cone.Vν (pos 2))
          ∙ homPresℤ· up (fst post Cone.Vν) (pos 2) ∙ kills Cone.V

  abstract
    vanishes : (f : S₊∙ 10 →∙ S₊∙ 7) → fst up (fst (π'∘∙Hom 17 f) ε) ≡ 1π' 24
    vanishes f = T.rec (ST.squash₂ _ _) (Extend.zero f)
      (Iso.fun ST.PathIdTrunc₀Iso (isContr→isProp (fourth-stem 1) ∣ f ∘∙ η₁₀ ∣₂ (1π' 11)))

-- The low representative of ε lives at S⁷. The factor at the right
-- is arbitrary, since π₂₄(S²¹) is reached from π₈(S⁵).
module E where
  private
    e = fst (Stem.stabilize 3 16)
    up = fst (fst (Stem.stabilize 8 3))
    x = fst (iterate 10 2 4) Low.generator
    Extends = λ (f : S₊∙ 8 →∙ S₊∙ 5) (g : S₊∙ 24 →∙ S₊∙ 21) → ∣ raise 7 4 16 f ∣₂ ≡ ∣ g ∣₂

    abstract
      switch : (f : S₊∙ 8 →∙ S₊∙ 5) (v : π' 15 (S₊∙ 7)) →
        fst (π'∘∙Hom 23 (raise 7 4 8 f)) (fst (iterate 14 6 9) v) ≡ 1π' 24 →
        ST.map (_∘∙ raise 7 4 16 f) (fst (iterate 14 6 6) v) ≡ 1π' 24
      switch f = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _))
        (Join.At.interchange f)

      right : (f : S₊∙ 8 →∙ S₊∙ 5) → ST.map (_∘∙ raise 7 4 16 f) (up ε) ≡ 1π' 24
      right f = switch f x (sym (Post.natural 17 9 6 (raise 7 4 2 f) 6 ε)
        ∙ Left.vanishes (raise 7 4 2 f))

      desuspend : (g : S₊∙ 24 →∙ S₊∙ 21) → T.∥ Σ[ f ∈ (S₊∙ 8 →∙ S₊∙ 5) ] Extends f g ∥₁
      desuspend g = at (invEq e ∣ g ∣₂) (secEq e _)
        where
        at : (v : fst (Stem.G 3 0)) → fst e v ≡ ∣ g ∣₂ →
          T.∥ Σ[ f ∈ (S₊∙ 8 →∙ S₊∙ 5) ] Extends f g ∥₁
        at = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁))
          (λ f p → T.∣ f , sym (Stem.on-representative 3 f 16) ∙ p ∣₁)

  abstract
    vanishes : (g : S₊∙ 24 →∙ S₊∙ 21) → ST.map (_∘∙ g) (up ε) ≡ 1π' 24
    vanishes g = T.rec (ST.squash₂ _ _) (λ { (f , p) →
      T.rec (ST.squash₂ _ _) (λ q → cong (λ h → ST.map (_∘∙ h) (up ε)) (sym q)
        ∙ right f) (Iso.fun ST.PathIdTrunc₀Iso p) }) (desuspend g)

-- Use ε = ν̄ + ση and the vanishing of the fourth stem.
module Products where
  private
    module A = GroupStr (snd (Stem.G 11 0))
    module B = GroupStr (snd (Stem.G 8 0))
    up = GroupEquiv→GroupHom (Stem.stabilize 8 3)


    abstract
      factors : (f : S₊∙ 17 →∙ S₊∙ 10) (g : S₊∙ 18 →∙ S₊∙ 17) →
        (h : S₊∙ 24 →∙ S₊∙ 21) → ST.map (_∘∙ h) (fst up ∣ f ∘∙ g ∣₂) ≡ 1π' 24
      factors f g h = cong (ST.map (_∘∙ h)) (Post.natural 17 16 9 f 3 ∣ g ∣₂)
        ∙ cong ∣_∣₂ (∘∙-assoc (raise 16 9 3 f) (raise 17 16 3 g) h)
        ∙ cong (fst post) (isContr→isProp (fourth-stem 14) ∣ raise 17 16 3 g ∘∙ h ∣₂ (1π' 24))
        ∙ pres1 (snd post)
        where
        post : GroupHom (Stem.G 4 14) (Stem.G 11 0)
        post = π'∘∙Hom 23 (raise 16 9 3 f)

      subtract : (f : GroupHom (Stem.G 8 0) (Stem.G 11 0)) (x y z : fst (Stem.G 8 0)) →
        z ≡ x B.· y → isInKer f y → isInKer f z → isInKer f x
      subtract f x y z p q r = sym (cong (fst f x A.·_) q ∙ A.·IdR _)
        ∙ sym (pres· (snd f) x y) ∙ cong (fst f) (sym p) ∙ r

  module Right (g : S₊∙ 24 →∙ S₊∙ 21) where
    read = compGroupHom up (StableRight.precompose 3 16 g (S₊∙ 13))

    abstract
      second : isInKer read ση
      second = factors (Hopf.σ 1) η₁₇ g

      first : isInKer read ν̄
      first = subtract read ν̄ ση ε epsilon second (E.vanishes g)

open import EleventhStemCandidate using (Candidate; exists; right; module Bracket)
open import EleventhProducts using (pre; bar; product; alternatives)
import EleventhCoset as Coset

private
  G = Stem.G 11 0
  module A = GroupStr (snd G)
  abstract
    right-zero : (g : S₊∙ 23 →∙ S₊∙ 20) → isInKer (Pre.With.At.by g (S₊∙ 13)) bar
    right-zero g = Products.Right.first (suspMap 22 g)

    cancel : (x y z : fst G) → z ≡ A.1g → T.∥ (x ≡ y) ⊎ (z A.· x ≡ y) ∥₁ → x ≡ y
    cancel x y z e = T.rec (A.is-set _ _)
      (λ { (inl p) → p ; (inr p) → sym (cong (A._· x) e ∙ A.·IdL _) ∙ p })

abstract
  product-zero : product ≡ 1π' 24
  product-zero = right-zero right

  indeterminacy : (a : fst (Stem.G 8 3)) → isInKer pre a
  indeterminacy a = Sum.rec (λ p → p) (λ p → p ∙ product-zero) (alternatives a)

  unique : isProp Candidate
  unique c d = Σ≡Prop {B = Bracket.Member} (λ _ → T.squash₁) {u = c} {v = d}
    (cancel (fst c) (fst d) product product-zero (transport (Coset.values c (fst d)) (snd d)))

candidate : Candidate
candidate = T.rec unique (λ c → c) exists

contractible : isContr Candidate
contractible = candidate , unique candidate
