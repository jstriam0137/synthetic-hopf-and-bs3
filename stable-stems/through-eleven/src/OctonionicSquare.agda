{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OctonionicSquare where

-- The two components of a Whitehead square precomposed by any
-- suspension. The sign of the square is fixed once, in dimension 15.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_; _∘∙_; ∘∙-assoc)
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Nat using (ℕ; suc; snotz) renaming (_·_ to _*_)
open import Cubical.Data.Nat.Mod using (_mod_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom; isInKer; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; compSurjective; GroupEquiv→GroupHom)
open import StemThree.FiniteFamilyBound using (ImageBound; Bound)
open import CyclicKernel using (module Relation)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.Projection using (A; D₇; module W)
open import StemSeven.SuspensionZero using (first)
open import HopfLiftDesuspension using (suspend-composite-at)
open import BS3OctonionicProjection using (projection; spherical)
open import StableStems.Third using (third-stem; third-stem-at-one)
open import LowProducts using (η; ν; η³≡12ν)
open import MuProduct using (module Triple; module Right)
open import StemSeven.Cyclic120 using (module Chart)
open import UnstableClient using (fourteen-seven)
import StemSeven.Client as Seven
import SevenLiftClass as L
import StemSeven.EtaPre as Pre
import StemSeven.NormalForm as Form
import StemSeven.Reduction as Reduction
import StemSeven.Signs as Signs
import OctonionicSplitting as Oct
import TenthKernels as K
import TenthSuspensions as E

private
  open IsGroupHom
  module N = Form.On projection spherical
  module R = Reduction.On projection spherical
  module H = GroupStr (snd A)

δ : fst D₇
δ = N.carry

-- Write the oriented square as twice the projection minus Eδ.
private
  abstract
    oriented : (pos 2 ℤ[ A ]· R.h) H.· H.inv (fst first δ) ≡ R.v
    oriented = cong (λ z → t H.· H.inv z) N.correction
      ∙ cong (t H.·_) (GroupTheory.invDistr A t (H.inv R.v)
        ∙ cong (H._· H.inv t) (GroupTheory.invInv A R.v))
      ∙ H.·Assoc t R.v (H.inv t) ∙ cong (H._· H.inv t) (π'-comm 13 {A = S₊∙ 8} t R.v)
      ∙ sym (H.·Assoc R.v t (H.inv t)) ∙ cong (R.v H.·_) (H.·InvR t) ∙ H.·IdR _
      where
      t : fst A
      t = pos 2 ℤ[ A ]· R.h

module On (m : ℕ) (g : S₊∙ (suc m) →∙ S₊∙ 14) where
  D = π'Gr m (S₊∙ 7)
  F = π'Gr (suc m) (S₊∙ 15)
  G = π'Gr (suc m) (S₊∙ 8)
  private
    module B = GroupStr (snd G)
    module V = GroupStr (snd D)
    module U = GroupStr (snd F)
    module S = Signs.At G
    module SA = S.Abelian (π'-comm m {A = S₊∙ 8})
    f = Pre.With.At.by g (S₊∙ 8)
    post = π'∘∙Hom (suc m) projection
    E₇ = suspMapπ'Hom {A = S₊∙ 7} m
    e = fst (Oct.splitting m)

  square : fst G
  square = fst f W.square
  top : fst F
  top = ∣ suspMap m g ∣₂
  bottom : fst D
  bottom = ST.map (_∘∙ g) δ

  -- Coordinates (a, -b) in the unsigned splitting.
  value : fst F → fst D → fst G
  value a b = fst post a B.· B.inv (fst E₇ b)

  private
    abstract
      natural : (d : fst D₇) → fst E₇ (ST.map (_∘∙ g) d) ≡ fst f (fst first d)
      natural = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        cong ∣_∣₂ (suspend-composite-at 13 m u g)

      split : (a : fst F) (b : fst D) → fst e (a , V.inv b) ≡ value a b
      split a b = Oct.formula m a (V.inv b) ∙ cong (fst post a B.·_) (presinv (snd E₇) b)

      vanish : (a : fst F) (b : fst D) → value a b ≡ B.1g → (a ≡ U.1g) × (b ≡ V.1g)
      vanish a b p = cong fst q , sym (GroupTheory.invInv D b)
        ∙ cong V.inv (cong snd q) ∙ GroupTheory.inv1g D
        where
        q : (a , V.inv b) ≡ (U.1g , V.1g)
        q = sym (retEq e _) ∙ cong (invEq e)
          (split a b ∙ p ∙ sym (pres1 (snd (Oct.splitting m)))) ∙ retEq e _

      scale : (k : ℕ) (a : fst F) (b : fst D) →
        pos k ℤ[ G ]· value a b ≡ value (pos k ℤ[ F ]· a) (pos k ℤ[ D ]· b)
      scale k a b = pres· (snd h) _ _ ∙ cong₂ B._·_
        (sym (homPresℤ· post a (pos k)))
        (presinv (snd h) _ ∙ cong B.inv (sym (homPresℤ· E₇ b (pos k))))
        where
        h : GroupHom G G
        h = Torsion.scale G (π'-comm m {A = S₊∙ 8}) k

  abstract
    coordinates : S.Signed (fst e (pos 2 ℤ[ F ]· top , V.inv bottom)) square
    coordinates = subst (λ u → S.Signed u square) (sym path) (S.map f R.sign)
      where
      path : fst e (pos 2 ℤ[ F ]· top , V.inv bottom) ≡ fst f R.v
      path = split _ _ ∙ cong₂ B._·_ (homPresℤ· post top (pos 2)
          ∙ sym (homPresℤ· f R.h (pos 2)))
        (cong B.inv (natural δ) ∙ sym (presinv (snd f) _))
        ∙ sym (pres· (snd f) _ _) ∙ cong (fst f) oriented

    power : (k : ℕ) → S.Signed
      (value (pos (k * 2) ℤ[ F ]· top) (pos k ℤ[ D ]· bottom)) (pos k ℤ[ G ]· square)
    power k = subst (λ u → S.Signed u (pos k ℤ[ G ]· square))
      (cong (pos k ℤ[ G ]·_) (split _ _) ∙ scale k _ _
        ∙ cong (λ z → value z (pos k ℤ[ D ]· bottom)) (sym (multiply F top k 2)))
      (SA.scale (pos k) coordinates)

    necessary : (k : ℕ) → pos k ℤ[ G ]· square ≡ B.1g →
      (pos (k * 2) ℤ[ F ]· top ≡ U.1g) × (pos k ℤ[ D ]· bottom ≡ V.1g)
    necessary k p = vanish _ _ (S.zero (power k) p)

    sufficient : (k : ℕ) → pos (k * 2) ℤ[ F ]· top ≡ U.1g →
      pos k ℤ[ D ]· bottom ≡ V.1g → pos k ℤ[ G ]· square ≡ B.1g
    sufficient k p q = S.zero (S.reverse (power k)) (cong₂ value p q
      ∙ sym (split _ _) ∙ cong (λ b → fst e (U.1g , b)) (GroupTheory.inv1g D)
      ∙ pres1 (snd (Oct.splitting m)))

-- If a map out of a cyclic group sends the generator to an involution,
-- all elements not divisible by two have that same image.
module OddImage {U V : Group₀} (comm : Comm U) (x : fst U) (f : GroupHom U V)
  (two : pos 2 ℤ[ V ]· fst f x ≡ GroupStr.1g (snd V)) where
  private
    module U = GroupStr (snd U)
    module V = GroupStr (snd V)
    module D = Signs.At U
    twice = Torsion.scale U comm 2

    cases : (k : ℕ) → D.Half (pos k ℤ[ U ]· x) ⊎ (fst f (pos k ℤ[ U ]· x) ≡ fst f x)
    cases 0 = inl (U.1g , rUnitℤ· U (pos 2))
    cases 1 = inr (cong (fst f) (U.·IdR x))
    cases (suc (suc k)) with cases k
    ... | inl (d , p) = inl (x U.· d , pres· (snd twice) x d
      ∙ cong₂ U._·_ (D.double x) p ∙ sym (U.·Assoc x x _))
    ... | inr p = inr (pres· (snd f) x _
      ∙ cong (fst f x V.·_) (pres· (snd f) x _ ∙ cong (fst f x V.·_) p
        ∙ sym (cong (fst f x V.·_) (V.·IdR _)) ∙ two) ∙ V.·IdR _)

  abstract
    read : (z : fst U) (k : ℕ) → pos k ℤ[ U ]· x ≡ z → ¬ D.Half z → fst f z ≡ fst f x
    read z k q nz with cases k
    ... | inl p = Empty.rec (nz (subst D.Half q p))
    ... | inr p = cong (fst f) (sym q) ∙ p

-- Now take g = ν₁₄. In π₁₈(S⁸) the C₂₄ coordinate of w₈ν₁₅ is ±2ν₁₅.
-- The other coordinate determines whether its order is 12 or 24.
module Tenth where
  module X = On 16 (ν 9)
  private
    module C = K.K₈.C
    module B = GroupStr (snd X.G)
    module V = GroupStr (snd X.D)

    abstract
      top-mark : C.generator ≡ X.top
      top-mark = third-stem-at-one 10

      square-mark : K.K₈.u ≡ X.square
      square-mark = K.mark-eight

  δ·η³ : fst X.D
  δ·η³ = ST.map (_∘∙ ((η 11 ∘∙ η 12) ∘∙ η 13)) δ

  private
    abstract
      cube : ∣ (η 11 ∘∙ η 12) ∘∙ η 13 ∣₂ ≡ pos 12 ℤ[ π'Gr 16 (S₊∙ 14) ]· ∣ ν 9 ∣₂
      cube = Triple.suspend 4 5 6 7 (η 2) (η 3) (η 4) (ν 0) (pos 12)
        (cong ∣_∣₂ (∘∙-assoc (η 2) (η 3) (η 4)) ∙ η³≡12ν) 9

      apply : (d : fst D₇) → ST.map (_∘∙ ((η 11 ∘∙ η 12) ∘∙ η 13)) d ≡
        pos 12 ℤ[ X.D ]· ST.map (_∘∙ ν 9) d
      apply = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        cong (fst (π'∘∙Hom 16 u)) cube ∙ homPresℤ· (π'∘∙Hom 16 u) ∣ ν 9 ∣₂ (pos 12)

  abstract
    divisibility : (k : ℕ) → pos k ℤ[ X.G ]· K.K₈.u ≡ B.1g → (k * 2) mod 24 ≡ 0
    divisibility k p = C.detect (k * 2) (cong (pos (k * 2) ℤ[ X.F ]·_) top-mark
      ∙ fst (X.necessary k (cong (pos k ℤ[ X.G ]·_) (sym square-mark) ∙ p)))

    eight-nonzero : ¬ (pos 8 ℤ[ X.G ]· K.K₈.u ≡ B.1g)
    eight-nonzero p = snotz (divisibility 8 p)

    twelfth : (pos 12 ℤ[ X.G ]· K.K₈.u ≡ B.1g) ≡ (δ·η³ ≡ V.1g)
    twelfth = hPropExt (B.is-set _ _) (V.is-set _ _)
      (λ p → apply δ ∙ snd (X.necessary 12 (cong (pos 12 ℤ[ X.G ]·_) (sym square-mark) ∙ p)))
      (λ q → cong (pos 12 ℤ[ X.G ]·_) square-mark
        ∙ X.sufficient 12 (C.period X.top) (sym (apply δ) ∙ q))

  -- Match the remaining test to the old ninth-diagonal class a.
  -- No compatibility between the chosen C₁₂₀ generator and δ is needed.
  private
    module D = Chart 119 D₇ fourteen-seven
    module First = Right (S₊∙ 7) 11
    module Odd = OddImage (π'-comm 12 {A = S₊∙ 7}) L.σ′ First.by-η (First.twice L.σ′)

    abstract
      first-bit : fst First.by-η δ ≡ fst First.by-η L.σ′
      first-bit = Odd.read δ (fst (invEq (fst fourteen-seven) δ)) (D.generates δ)
        (λ h → Seven.On.no-half projection spherical (N.half-to-square h))

      reassociate : (x : fst D₇) → ST.map (_∘∙ ((η 11 ∘∙ η 12) ∘∙ η 13)) x ≡
        ST.map (_∘∙ η 13) (ST.map (_∘∙ η 12) (fst First.by-η x))
      reassociate = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        cong ∣_∣₂ (sym (∘∙-assoc u (η 11 ∘∙ η 12) (η 13))
          ∙ cong (_∘∙ η 13) (sym (∘∙-assoc u (η 11) (η 12))))

  aη : fst X.D
  aη = fst (Right.by-η (S₊∙ 7) 13) L.a

  abstract
    comparison : δ·η³ ≡ aη
    comparison = reassociate δ ∙ cong (λ z → ST.map (_∘∙ η 13) (ST.map (_∘∙ η 12) z)) first-bit

    remaining : (pos 12 ℤ[ X.G ]· K.K₈.u ≡ B.1g) ≡ (aη ≡ V.1g)
    remaining = twelfth ∙ cong (_≡ V.1g) comparison

  module FullOrder (nz : ¬ (aη ≡ V.1g)) where
    open K.AtEight eight-nonzero (λ p → nz (transport remaining p)) public

  -- In fact the two-fold suspension image alone suffices. This route
  -- needs neither a bound on all of π₁₇(S⁷) nor nonvanishing of aη.
  double = compGroupHom (suspMapπ'Hom {A = S₊∙ 7} 16) E.E₈

  private
    e = Oct.splitting 16
    h = compGroupHom (GroupEquiv→GroupHom e) E.E₈
    module S = Signs.At (E.A 9)

    abstract
      onto : isSurjective h
      onto = compSurjective (GroupEquiv→GroupHom e) E.E₈
        (λ x → T.∣ invEq (fst e) x , secEq (fst e) x ∣₁) E.onto-eight

      relation : isInKer h ((pos 2 ℤ[ X.F ]· X.top) , V.inv X.bottom)
      relation = S.zero (S.map E.E₈ X.coordinates)
        (cong (fst E.E₈) (sym square-mark) ∙ K.K₈.killed C.generator)

    module Cover = Relation X.top
      (λ a → pos (fst (invEq (fst (third-stem 10)) a)) ,
        cong (pos (fst (invEq (fst (third-stem 10)) a)) ℤ[ X.F ]·_) (sym top-mark)
          ∙ C.generates a) h

    abstract
      tail : (v : fst X.D) → Cover.tail v ≡ fst double v
      tail v = cong (fst E.E₈) (Oct.formula 16 (1π' 18) v
        ∙ cong (B._· fst (suspMapπ'Hom {A = S₊∙ 7} 16) v) (pres1 (snd (π'∘∙Hom 17 projection)))
        ∙ B.·IdL _)

  abstract
    from-image : (k : ℕ) → ImageBound k (fst double) → Bound (2 * k) (fst (E.A 9))
    from-image k small = Cover.bound onto 1 (V.inv X.bottom) relation k
      (λ l f → T.map (λ { (c , p) → c , λ i j q →
        tail (f i) ∙ p i j q ∙ sym (tail (f j)) }) (small l f))
