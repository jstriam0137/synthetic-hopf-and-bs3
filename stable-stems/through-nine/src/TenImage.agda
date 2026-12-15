{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenImage where

-- The two James exact sequences and the cohomology obstruction
-- determine π₁₉(S¹⁰) over π₂₀(S¹¹). The first coordinate is half
-- the integral Hopf invariant. The second is ordinary suspension.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int using (ℤ; pos; -_; _·_; _+_; abs; ⊎→abs; ·DistL+; ·rCancel; ·lCancel; ·Comm; isSetℤ)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Sigma using (_×_; ≡-×)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup; negEquivℤ)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·; ℤ·≡·)
open import StemThree.CyclicCoordinateBound using (modulo; modulo-zero-multiple)
import Cubical.Data.Empty as Empty
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
import HopfInvariantSection as S

open import Cubical.Foundations.Equiv using (secEq; retEq; invEq)
open import Cubical.Foundations.Isomorphism using (invIso)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.Homotopy.Connected using (isConnectedFunSubtr)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.HopfInvariant.Homomorphism using (GroupHom-HopfInvariant-π')
open import HopfKernel.AttachmentKernel using (post-injective; post-surjective)
open import HopfStable.PositiveHopf using (degree-basis)
open import StemSeven.JamesCyclicImage using (module Argument)
import StemSeven.JamesStage as J
import HopfKernel.WhiteheadSquare as Squares
import CriticalEleven
open import NineKernel using (A₉; stable)
open import NineKernel public using (E₉) renaming (two to exponent)
import TenImageCone

-- The James boundary and the integral Hopf invariant have the same
-- kernel. We need only the nonzero value on the square, with no
-- choice of common orientation on the two integral targets.
module RankOneKernel where
  -- Two integer coordinates on a group have the same kernel if one
  -- factors through the other and takes a nonzero value.
  open import Cubical.Relation.Nullary using (¬_)

  module On (A : Group₀) (p h : GroupHom A ℤGroup)
    (kernel : (x : fst A) → isInKer p x → isInKer h x)
    (w : fst A) (nz : ¬ isInKer h w) where

    abstract
      reflect : (x : fst A) → isInKer h x → isInKer p x
      reflect x z = ·rCancel (fst h w) (fst p x) (pos 0)
        (ℤ·≡· (fst p x) (fst h w) ∙ sym (homPresℤ· h w (fst p x))
          ∙ Argument.transfer p h kernel (fst p x ℤ[ A ]· w) (fst p w ℤ[ A ]· x)
            (homPresℤ· p w (fst p x) ∙ sym (ℤ·≡· (fst p x) (fst p w))
             ∙ ·Comm (fst p x) (fst p w) ∙ ℤ·≡· (fst p w) (fst p x)
             ∙ sym (homPresℤ· p x (fst p w)))
          ∙ homPresℤ· h x (fst p w) ∙ cong (fst p w ℤ[ ℤGroup ]·_) z
          ∙ rUnitℤ· ℤGroup (fst p w) ∙ sym (ℤ·≡· (pos 0) (fst h w)))
        nz

-- A cyclic kernel with a signed value of two and no unit value
-- gives a canonical half-invariant and product decomposition.
-- Adapted from StemSeven.SixParity and StemSeven.SixSplit.
module Split (P A B : Group₀) (i : GroupHom P A) (H : GroupHom A ℤGroup)
  (E : GroupHom A B) (onto : isSurjective E)
  (zero : (x : fst P) → isInKer H (fst i x))
  (lift-zero : (x : fst A) → isInKer H x → isInIm i x)
  (w : fst A) (vanish : isInKer E w)
  (kernel : (x : fst A) → isInKer E x → T.∥ Σ[ k ∈ ℤ ] k ℤ[ A ]· w ≡ x ∥₁)
  (signed : (fst H w ≡ pos 2) ⊎ (fst H w ≡ - pos 2))
  (no-one : (x : fst A) → fst H x ≡ pos 1 → Empty.⊥) where

  private
    module U = GroupStr (snd A)
    module V = GroupStr (snd B)
    module Z = GroupStr (snd ℤGroup)
    module F = GroupStr (snd (ℤGroup/ 2))
    open IsGroupHom
    modH = compGroupHom H (modulo 1)
    module D = S.Detect H E w (λ z → snotz (sym (⊎→abs _ 2 signed) ∙ cong abs z)) kernel

    abstract
      positive : Σ[ u ∈ fst A ] ((fst H u ≡ pos 2) × isInKer E u)
      positive = choose signed
        where
        choose : (fst H w ≡ pos 2) ⊎ (fst H w ≡ - pos 2) →
          Σ[ u ∈ fst A ] ((fst H u ≡ pos 2) × isInKer E u)
        choose (inl p) = w , p , vanish
        choose (inr p) = U.inv w , (presinv (snd H) w ∙ cong -_ p) ,
          (presinv (snd E) w ∙ cong V.inv vanish ∙ GroupTheory.inv1g B)

      scale : (k : ℤ) → Σ[ u ∈ fst A ] ((fst H u ≡ k · pos 2) × isInKer E u)
      scale k = k ℤ[ A ]· fst positive ,
        (homPresℤ· H (fst positive) k ∙ cong (k ℤ[ ℤGroup ]·_) (fst (snd positive))
          ∙ sym (ℤ·≡· k (pos 2))) ,
        (homPresℤ· E (fst positive) k ∙ cong (k ℤ[ B ]·_) (snd (snd positive))
          ∙ rUnitℤ· B k)

      fit : (z : ℤ) → isInKer (modulo 1) z → Σ[ u ∈ fst A ] fst H u ≡ z
      fit z p = let k , q = modulo-zero-multiple 1 z p
                    u , r , _ = scale k
        in u , r ∙ q

      impossible : (a : fst A) → fst modH a ≡ fone → Empty.⊥
      impossible a p = no-one (U.inv (fst z) U.· a)
        (pres· (snd H) _ a ∙ cong (Z._· fst H a)
          (presinv (snd H) _ ∙ cong Z.inv (snd z)) ∙ cong (Z.inv d Z.·_)
            (sym (sym (Z.·Assoc (fst H a) (Z.inv (pos 1)) (pos 1))
            ∙ cong (fst H a Z.·_) (Z.·InvL (pos 1)) ∙ Z.·IdR _))
          ∙ Z.·Assoc (Z.inv d) d (pos 1) ∙ cong (Z._· pos 1) (Z.·InvL d) ∙ Z.·IdL (pos 1))
        where
        d : ℤ
        d = fst H a Z.· Z.inv (pos 1)
        z : Σ[ u ∈ fst A ] fst H u ≡ d
        z = fit d (pres· (snd (modulo 1)) _ _ ∙ cong₂ F._·_ p (presinv (snd (modulo 1)) (pos 1)) ∙ F.·InvR fone)

  abstract
    parity : (a : fst A) → isInKer modH a
    parity a = ℤ/2-elim {A = λ j → fst modH a ≡ j → fst modH a ≡ fzero}
      (λ p → p) (λ p → Empty.rec (impossible a p)) (fst modH a) refl

  C = DirProd ℤGroup B
  half : fst A → ℤ
  half a = fst (modulo-zero-multiple 1 (fst H a) (parity a))

  abstract
    twice-half : (a : fst A) → half a · pos 2 ≡ fst H a
    twice-half a = snd (modulo-zero-multiple 1 (fst H a) (parity a))

    double-onto : isSurjective (compGroupHom i E)
    double-onto b = T.rec T.squash₁ (λ { (a , p) → correct a p (scale (half a)) }) (onto b)
      where
      correct : (a : fst A) → fst E a ≡ b →
        (Σ[ u ∈ fst A ] ((fst H u ≡ half a · pos 2) × isInKer E u)) → isInIm (compGroupHom i E) b
      correct a p (u , q , r) = T.map (λ { (x , e) → x , cong (fst E) e
        ∙ pres· (snd E) (U.inv u) a ∙ cong₂ V._·_
          (presinv (snd E) u ∙ cong V.inv r ∙ GroupTheory.inv1g B) p ∙ V.·IdL _ })
        (lift-zero (U.inv u U.· a) (pres· (snd H) _ a
          ∙ cong (Z._· fst H a) (presinv (snd H) u ∙ cong Z.inv (q ∙ twice-half a)) ∙ Z.·InvL _))

    double-kernel : (x : fst P) → isInKer (compGroupHom i E) x → isInKer i x
    double-kernel x p = D.distinguishes _ _ (zero x) (pres1 (snd H)) (p ∙ sym (pres1 (snd E)))

  private
    cancel : (x y : ℤ) → x · pos 2 ≡ y · pos 2 → x ≡ y
    cancel x y p = ·rCancel (pos 2) x y p (λ z → snotz (cong abs z))

    abstract
      additive : (a b : fst A) → half (a U.· b) ≡ half a + half b
      additive a b = cancel _ _ (twice-half (a U.· b) ∙ pres· (snd H) a b
        ∙ sym (·DistL+ (half a) (half b) (pos 2) ∙ cong₂ _+_ (twice-half a) (twice-half b)))

    both : GroupHom A C
    both = (λ a → half a , fst E a) ,
      makeIsGroupHom (λ a b → ≡-× (additive a b) (pres· (snd E) a b))

    abstract
      mono : isInjective both
      mono a p = D.distinguishes a U.1g (sym (twice-half a) ∙ cong (_· pos 2) (cong fst p))
        (pres1 (snd H)) (cong snd p ∙ sym (pres1 (snd E)))

      surj : isSurjective both
      surj (k , b) = let a , coord , null = scale k in T.map (λ { (v , p) →
        (a U.· fst i v) , ≡-× (cancel _ _ (twice-half (a U.· fst i v) ∙ pres· (snd H) a (fst i v)
          ∙ cong₂ _+_ coord (zero v) ∙ Z.·IdR _))
        (pres· (snd E) a (fst i v) ∙ cong₂ V._·_ null p ∙ V.·IdL b) })
        (double-onto b)

    bij : BijectionIso A C
    BijectionIso.fun bij = both
    BijectionIso.inj bij = mono
    BijectionIso.surj bij = surj

  chart : GroupEquiv A C
  chart = BijectionIsoToGroupEquiv bij

  formula : (a : fst A) → fst (fst chart) a ≡ (half a , fst E a)
  formula a = refl

-- The critical sequence on S¹⁰.
module W = CriticalEleven.Ten
module Whitehead = Squares.Whitehead.Even 8 (invIso (IsoSphereJoin 9 9)) refl tt

A = π'Gr 18 (S₊∙ 10)
H = GroupHom-HopfInvariant-π' 8

private
  f = compGroupHom E₉ H

abstract
  first-invariant : (x : fst A₉) → fst H (fst E₉ x) ≡ pos 0
  first-invariant x = ·lCancel (pos 2) (fst H (fst E₉ x)) (pos 0)
    (ℤ·≡· (pos 2) (fst H (fst E₉ x)) ∙ sym (homPresℤ· f x (pos 2))
      ∙ cong (fst f) (exponent x) ∙ IsGroupHom.pres1 (snd f))
    (λ p → snotz (cong abs p))

private
  module M = J.At 7
  module R = M.InDegree 17
  F = π'Gr 16 M.Q.fib
  bij : BijectionIso (π'Gr 16 (S₊∙ 17)) F
  BijectionIso.fun bij = π'∘∙Hom 16 M.rim
  BijectionIso.inj bij = post-injective 16 M.rim (isConnectedFunSubtr 19 6 _ M.rim-connected)
  BijectionIso.surj bij = post-surjective 16 M.rim (isConnectedFunSubtr 18 7 _ M.rim-connected)
  basis = compGroupEquiv (degree-basis 16) (BijectionIsoToGroupEquiv bij)
  e = R.equiv (7 , refl)
  back = GroupEquiv→GroupHom (invGroupEquiv e)
  p = M.Q.B→fib 16
  d = GroupEquiv→GroupHom (invGroupEquiv basis)
  coord = compGroupHom (compGroupHom back p) d
  open IsGroupHom

  abstract
    exact : (a : fst A) → isInKer coord a → isInIm E₉ a
    exact a z = T.map (λ { (b , r) → b , sym (R.realize-bottom b)
      ∙ cong (fst R.realize) r ∙ secEq (fst e) a })
      (M.Q.Ker-B→fib⊂Im-A→B 16 (fst back a)
        (sym (secEq (fst basis) _) ∙ cong (fst (fst basis)) (z ∙ sym (pres1 (snd d))) ∙ secEq (fst basis) _))

    kernel : (a : fst A) → isInKer coord a → isInKer H a
    kernel a z = T.rec (isSetℤ _ _) (λ { (b , r) →
      cong (fst H) (sym r) ∙ first-invariant b }) (exact a z)

  module Test = RankOneKernel.On A coord H kernel W.square (λ z → snotz (sym Whitehead.whitehead-invariant ∙ cong abs z))

abstract
  lift-zero : (a : fst A) → isInKer H a → isInIm E₉ a
  lift-zero a z = exact a (Test.reflect a z)

B = W.GΣ
E₁₀ = W.E

module Coordinates = Split A₉ A B E₉ H E₁₀ W.suspension-onto
  first-invariant lift-zero W.square W.square-suspends-to-zero W.kernel→multiple
  Whitehead.whitehead-invariant-signed TenImageCone.excludes

open Coordinates public using
  (parity; half; twice-half; double-onto; double-kernel; chart; formula)

-- Orient the free coordinate by the Whitehead square itself.
module Oriented where
  private
    open IsGroupHom
    module Basis (s : GroupEquiv ℤGroup ℤGroup) where
      place : GroupEquiv (DirProd ℤGroup B) A
      place = compGroupEquiv (GroupEquivDirProd s idGroupEquiv) (invGroupEquiv chart)

      abstract
        identify : (k : ℤ) (x : fst B) (a : fst A) →
          fst (fst s) k · pos 2 ≡ fst H a → fst E₁₀ a ≡ x →
          fst (fst place) (k , x) ≡ a
        identify k x a p q = cong (invEq (fst chart)) (≡-×
          (·rCancel (pos 2) (fst (fst s) k) (half a)
            (p ∙ sym (twice-half a)) (λ e → snotz (cong abs e)))
          (sym q)) ∙ retEq (fst chart) a

        projects : (k : ℤ) (x : fst B) → fst E₁₀ (fst (fst place) (k , x)) ≡ x
        projects k x = cong snd (secEq (fst chart) (fst (fst s) k , x))

    abstract
      orientation : Σ[ s ∈ GroupEquiv ℤGroup ℤGroup ]
        fst (fst s) (pos 1) · pos 2 ≡ fst H W.square
      orientation = choose Whitehead.whitehead-invariant-signed
        where
        choose : (fst H W.square ≡ pos 2) ⊎ (fst H W.square ≡ - pos 2) →
          Σ[ s ∈ GroupEquiv ℤGroup ℤGroup ] fst (fst s) (pos 1) · pos 2 ≡ fst H W.square
        choose (inl p) = idGroupEquiv , sym p
        choose (inr p) = negEquivℤ , sym p

    module Marked = Basis (fst orientation)

  equivalence : GroupEquiv (DirProd ℤGroup B) A
  equivalence = Marked.place

  abstract
    square : fst (fst equivalence) (pos 1 , 1π' 20) ≡ W.square
    square = Marked.identify (pos 1) (1π' 20) W.square (snd orientation) W.square-suspends-to-zero

    projection : (k : ℤ) (x : fst B) → fst E₁₀ (fst (fst equivalence) (k , x)) ≡ x
    projection = Marked.projects

    torsion : (x : fst A₉) → fst (fst equivalence) (pos 0 , fst stable x) ≡ fst E₉ x
    torsion x = Marked.identify (pos 0) (fst stable x) (fst E₉ x)
      (cong (_· pos 2) (pres1 (snd (fst orientation))) ∙ sym (first-invariant x)) refl
