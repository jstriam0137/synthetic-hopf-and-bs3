{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenFifthComplete where

-- The two adjacent order-three marks are ζ₅ α₁(16) and its suspension.
-- Neither of the two lower double suspensions in odd dimensions
-- carries the three-primary mark to the next odd sphere.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import ThreeByThree using (send; Period)

private module AdjacentThreeCharts where
  -- A single mark in the source, injection on 3-torsion and a
  -- three-value bound in the target give two compatible charts.
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Fin.Base using (Fin)
  open import Cubical.Data.Nat using (suc)
  import Cubical.Data.Empty as Empty
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.TorsionTransfer using (two)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInKer; isInIm; isInjective)
  open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
  open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
  open import StemSeven.TorsionTransfer using (Comm; module Torsion; module At)
  open import StemThree.FiniteFamilyBound using (Bound)
  import CyclicPrimaryImage as Image
  open IsGroupHom

  module Three {A : Group₀} (c : Comm A) (v : fst A)
      (p : Period 3 A v) (nz : ¬ (v ≡ GroupStr.1g (snd A))) where
    module M = Image.Three A c v p nz
    module T₃ = M.K
    private
      live : ¬ isInKer M.P.hom (1 , tt)
      live z = nz (sym (GroupStr.·IdR (snd A) v) ∙ cong fst z)

    chart : Bound 3 (fst T₃.group) → GroupEquiv (ℤGroup/ 3) T₃.group
    chart b = M.Three.For.chart tt M.P.hom live live b

    abstract
      one : (b : Bound 3 (fst T₃.group)) → fst (fst (fst (chart b)) (1 , tt)) ≡ v
      one b = GroupStr.·IdR (snd A) v

  module Along {A B : Group₀} (c : Comm A) (d : Comm B) (f : GroupHom A B)
    (injective : (x : fst A) → Period 3 A x → isInKer f x → x ≡ GroupStr.1g (snd A))
    (bound : Bound 3 (fst (Torsion.group B d 3))) where
    module R = At c d f 3
    private
      test : isInjective R.restriction
      test (x , p) e = kerGroup≡ R.X.scale (injective x p (cong fst e))

    abstract
      source : Bound 3 (fst R.X.group)
      source n u = T.map (λ { (v , t) → v , λ i j p → isInjective→isMono R.restriction test
        {x = u i} {y = u j} (t i j p) }) (bound n (λ i → fst R.restriction (u i)))

    module By (v : fst A) (p : Period 3 A v) (nz : ¬ (v ≡ GroupStr.1g (snd A))) where
      module X = Three c v p nz
      module Y = Three d (fst f v) (send {n = 3} f v p) (λ k → nz (injective v p k))

      left = X.chart source
      right = Y.chart bound

      abstract
        at-left : fst (fst (fst left) (1 , tt)) ≡ v
        at-left = X.one source

        at-right : fst (fst (fst right) (1 , tt)) ≡ fst f v
        at-right = Y.one bound

        disjoint : {C : Group₀} (g : GroupHom C A) → ¬ isInIm g v →
          (x : fst C) → Period 3 A (fst g x) → isInKer g x
        disjoint {C} g out x t = cases (invEq (fst left) (fst g x , t))
          (cong fst (secEq (fst left) (fst g x , t)))
          where
          cases : (i : Fin 3) → fst (fst (fst left) i) ≡ fst g x → isInKer g x
          cases (0 , _) q = sym q ∙ cong fst (pres1 (snd left))
          cases (1 , _) q = Empty.rec (out T.∣ x , sym q ∙ at-left ∣₁)
          cases (2 , _) q = Empty.rec (out T.∣ pos 2 ℤ[ C ]· x ,
            homPresℤ· g x (pos 2) ∙ cong (pos 2 ℤ[ A ]·_) (sym q)
              ∙ snd (two 1) A v p ∣₁)
          cases (suc (suc (suc _)) , ()) _

private module FourteenFifthMark where
  -- For every corrected cubic lift from stem eleven, ζ₅ α₁(16)
  -- has order three. It spans all right multiples by α₁(16).

  import Cubical.Data.Empty as Empty
  open import Cubical.Data.Nat using (ℕ)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.HITs.Sn using (S₊∙)

  private module FifthCubicOrder where
    -- A product of exponent three on the right factors through the
    -- order-nine coordinate of the eleventh stem.
    open import Cubical.Foundations.Equiv using (invEq; secEq)
    open import Cubical.Data.Sigma using (≡-×)
    open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInKer)
    open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; GroupEquiv→GroupHom; idGroupEquiv)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import StemSeven.TorsionTransfer using (inverse; module Torsion)
    open import StemSeven.Cyclic120 using (module Chart)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import ChosenCharts using (C; K; _⊕_)
    import CyclicPrimaryImage as Image

    X = π'Gr 15 (S₊∙ 5)
    Y = π'Gr 18 (S₊∙ 5)
    module Nine = Image.Primary X (π'-comm 14 {A = S₊∙ 5}) 9
    private
      module Two = Chart 1 (C 2) idGroupEquiv
      module Large = Chart 503 (C 504) idGroupEquiv
      abstract
        both : {A B : Group₀} (m : ℕ) (x : fst (A ⊕ B)) → Period m A (fst x) → Period m B (snd x) →
          Period m (A ⊕ B) x
        both {A} {B} m x a b = ≡-×
          (homPresℤ· {G = A ⊕ B} {H = A} (fst , makeIsGroupHom (λ _ _ → refl)) x (pos m) ∙ a)
          (homPresℤ· {G = A ⊕ B} {H = B} (snd , makeIsGroupHom (λ _ _ → refl)) x (pos m) ∙ b)

        product : {A B D : Group₀} (m : ℕ) (u : (x : fst A) → Period m A x)
          (v : (y : fst B) → Period m B y) (e : GroupEquiv (A ⊕ B) D) →
          (x : fst D) → Period m D x
        product {A} {B} {D} m u v e x = subst (Period m D) (secEq (fst e) x)
          (send {n = m} (GroupEquiv→GroupHom e) (invEq (fst e) x)
            (both {A} {B} m (invEq (fst e) x) (u _) (v _)))

        even : (k : ℕ) → (x : fst (C 2)) → Period (Cubical.Data.Nat._·_ k 2) (C 2) x
        even k x = multiply (C 2) x k 2 ∙ cong (pos k ℤ[ C 2 ]·_) (Two.period x)
          ∙ rUnitℤ· (C 2) (pos k)

      abstract
        klein : (x : fst K) → Period 504 K x
        klein x = both {C 2} {C 2} 504 x (even 252 (fst x)) (even 252 (snd x))

    module At (e : GroupEquiv (K ⊕ C 504) X)
      (f : GroupHom X Y) (three : (x : fst X) → Period 3 Y (fst f x))
      (exists : T.∥ Σ[ x ∈ fst X ] ¬ isInKer f x ∥₁)
      (ζ : fst X) (span : Nine.Spans ζ) where
      value = fst f ζ
      private
        abstract
          bound : (x : fst X) → Period 504 X x
          bound = product {K} {C 504} {X} 504 klein Large.period e

      abstract
        covers : (x : fst X) → Σ[ n ∈ ℕ ] pos n ℤ[ Y ]· value ≡ fst f x
        covers x = 2 Cubical.Data.Nat.· k , multiply Y value 2 k
          ∙ cong (pos 2 ℤ[ Y ]·_) (sym (homPresℤ· f ζ (pos k))
            ∙ cong (fst f) p ∙ homPresℤ· f x (pos 56))
          ∙ snd (inverse 3 56 2 37 refl) Y (fst f x) (three x)
          where
          entry : Σ[ n ∈ ℕ ] pos n ℤ[ X ]· ζ ≡ pos 56 ℤ[ X ]· x
          entry = span (pos 56 ℤ[ X ]· x) (sym (multiply X x 9 56) ∙ bound x)
          k : ℕ
          k = fst entry
          p : pos k ℤ[ X ]· ζ ≡ pos 56 ℤ[ X ]· x
          p = snd entry

        nonzero : ¬ (value ≡ 1π' 19)
        nonzero k = T.rec Empty.isProp⊥ (λ { (x , nz) → let n , p = covers x in nz
          (sym p ∙ cong (pos n ℤ[ Y ]·_) k ∙ rUnitℤ· Y (pos n)) }) exists

  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm; 1π')
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import Cubical.Algebra.Group.Morphisms using (isInIm)
  open import RimShift using (E₄)
  open import ChosenCharts using (module All)
  open import SuspensionComposition using (iterate)
  open import RimProjection using (complete)
  open import RimCubicWitness using (right)
  open import RimAttachingLift using (b)
  open import ElevenThreePrimary as Z using (Root)
  open FifthCubicOrder using (X; Y; module Nine)
  import FifthRimNonzero

  import BetaOne as B
  open S using (∣_∣₂)

  abstract
    right-three : (v : fst X) → Period 3 Y (fst right v)
    right-three = S.elim (λ _ → S.isSetPathImplicit) λ u →
      send {n = 3} (π'∘∙Hom 18 u) (fst (iterate 15 12 3) ∣ b ∣₂)
        (send {n = 3} (iterate 15 12 3) ∣ b ∣₂ (B.three 8))

  module Mark (w : Root) where
    private
      module M = FifthCubicOrder.At (All.sixteen-five complete) right right-three
        FifthRimNonzero.exists (Z.x w) (Nine.spans (Z.OnFive.chart w) (Z.x w) (Z.OnFive.at-one w))

    value : π' 19 (S₊∙ 5)
    value = fst right (Z.x w)

    abstract
      period : Period 3 Y value
      period = right-three (Z.x w)

      nonzero : ¬ (value ≡ 1π' 19)
      nonzero = M.nonzero

      covers : (x : fst X) → Σ[ n ∈ ℕ ] pos n ℤ[ Y ]· value ≡ fst right x
      covers = M.covers

      outside : ¬ isInIm E₄ value
      outside = T.rec Empty.isProp⊥ λ { (y , p) → T.rec Empty.isProp⊥ (λ { (x , nz) →
        let n , t = covers x in nz T.∣ pos n ℤ[ π'Gr 17 (S₊∙ 4) ]· y ,
          homPresℤ· E₄ y (pos n) ∙ cong (pos n ℤ[ Y ]·_) p ∙ t ∣₁ }) FifthRimNonzero.outside }

private module SixthFourteenBound where
  -- The exceptional James fibre at S⁶ contributes at most one
  -- C₃. All three-torsion on S⁶ desuspends from this term.
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm; 1π')
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import HopfKernel.AttachmentKernel using (post-surjective)
  open import StemSeven.TorsionTransfer using (module Torsion; two)
  open import StemThree.FiniteFamilyBound using (Bound; source-bound; image-via; isPropBound)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import FourteenthSixDescent using (A₆; A₇; E₆)
  open import FourteenthDescent using (A₉)
  open import SevenRestriction using (encode; u; letter; one)
  import JamesCupLift
  import SixthFibre
  import SevenThirdWitness as W
  import SevenThirdChart as C
  import SixthMooreInclusion
  import SixthMooreTwenty as M

  module T₆ = Torsion A₆ (π'-comm 18 {A = S₊∙ 6}) 3
  Odd = T₆.group
  private
    module Cup = JamesCupLift.At 4

    module On (h : Cup.James) (p : Cup.Agreement encode u h) where
      open SixthFibre.On h p using (module G)
      K = π'Gr 19 G.fib
      out = G.fib→A 19
      module R = SixthMooreInclusion.At h p

      abstract
        bound : Bound 3 (fst K)
        bound = T.rec (isPropBound _ _) (λ { (v , t) →
          StemThree.FiniteFamilyBound.surjection-bound (fst (π'∘∙Hom 19 v))
            (post-surjective 19 v t) M.bound }) R.comparison

        three : (x : fst K) → Period 3 K x
        three x = T.rec (ST.squash₂ _ _) (λ { (v , t) →
          T.rec (ST.squash₂ _ _) (λ { (a , s) → cong (pos 3 ℤ[ K ]·_) (sym s)
            ∙ send {n = 3} (π'∘∙Hom 19 v) a (M.period a) }) (post-surjective 19 v t x) }) R.comparison

        factor : (x : fst A₆) → isInKer E₆ x → isInIm out (pos 2 ℤ[ A₆ ]· x)
        factor x r = G.Ker-A→B⊂Im-fib→A 19 _
          (homPresℤ· (G.A→B 19) x (pos 2) ∙ W.At.kernel-two h p x r)

        kernel : (x : fst A₆) → isInKer E₆ x → Period 6 A₆ x
        kernel x r = multiply A₆ x 3 2 ∙ T.rec (ST.squash₂ _ _) (λ { (a , t) →
          cong (pos 3 ℤ[ A₆ ]·_) (sym t) ∙ send {n = 3} out a (three a) }) (factor x r)

        cover : (x : fst Odd) → isInKer E₆ (fst x) → isInIm out (fst x)
        cover (x , t) r = T.map (λ { (a , q) → pos 2 ℤ[ K ]· a ,
          homPresℤ· out a (pos 2) ∙ cong (pos 2 ℤ[ A₆ ]·_) q ∙ snd (two 1) A₆ x t }) (factor x r)

  abstract
    kernel : (x : fst A₆) → isInKer E₆ x → Period 6 A₆ x
    kernel x r = T.rec (ST.squash₂ _ _) (λ { (h , p) → On.kernel h p x r })
      (Cup.extension encode one u letter)

  module At (exp₉ : (x : fst A₉) → Period 64 A₉ x) where
    module Top = C.At exp₉
    abstract
      killed : (x : fst Odd) → isInKer E₆ (fst x)
      killed (x , r) = Top.misses x (send {n = 3} E₆ x r)

      bound : Bound 3 (fst Odd)
      bound = T.rec (isPropBound _ _) (λ { (h , p) →
        let module D = On h p in
        λ n f → T.map (λ { (l , t) → l , λ i j r → kerGroup≡ T₆.scale (t i j r) })
          (image-via {A = fst Odd} fst (fst D.out) (λ x → D.cover x (killed x))
            (source-bound (fst D.out) D.bound) n f) }) (Cup.extension encode one u letter)

      exponent : (x : fst A₆) → Period 384 A₆ x
      exponent x = multiply A₆ x 6 64 ∙ kernel _ (Top.misses _
        (cong (pos 3 ℤ[ A₇ ]·_) (homPresℤ· E₆ x (pos 64)) ∙ Top.period _))

open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ChosenCharts using (C; _⊕_)
open import ElevenThreePrimary using (Root; roots)
open import FourteenFifthBinary using (binary; double-fifteen)
open import FourteenFifthBounds using (five; nine)
open import FourteenOddDouble using (A₃; A₄; A₅; A₆; E₄; E₅; E₆; E²)
open import SuspensionComposition using (iterate)

import FifthFourteenKernel

import StemSeven.CoprimeSplit as CRT

private
  module T₅ = Torsion A₅ (π'-comm 17 {A = S₊∙ 5}) 3
  module T₆ = Torsion A₆ (π'-comm 18 {A = S₊∙ 6}) 3
module D = SixthFourteenBound.At nine
private
  module Both = AdjacentThreeCharts.Along
    (π'-comm 17 {A = S₊∙ 5}) (π'-comm 18 {A = S₊∙ 6}) E₅ FifthFourteenKernel.injective D.bound
module Split = CRT.On A₅ (π'-comm 17 {A = S₊∙ 5})
P = (C 2 ⊕ C 2) ⊕ C 3

module Mark (w : Root) where
  open FourteenFifthMark.Mark w public
  module A = Both.By value period nonzero

  five-three : GroupEquiv (C 3) T₅.group
  five-three = A.left

  six-three : GroupEquiv (C 3) T₆.group
  six-three = A.right

  chart : GroupEquiv P A₅
  chart = compGroupEquiv (CRT.product binary five-three)
    (compGroupEquiv (Split.Split.equivalence 2 3 (inverse 2 3 1 1 refl)) (Split.full 6 five))

  abstract
    at-five : fst (fst (fst five-three) (1 , tt)) ≡ value
    at-five = A.at-left

    at-six : fst (fst (fst six-three) (1 , tt)) ≡ fst E₅ value
    at-six = A.at-right

    incoming : (x : fst A₄) → Period 3 A₅ (fst E₄ x) → isInKer E₄ x
    incoming = A.disjoint E₄ outside

    outgoing : isInKer E₆ (fst E₅ value)
    outgoing = D.killed (fst E₅ value , send {n = 3} E₅ value period)

abstract
  nineteen-five : T.∥ GroupEquiv P (π'Gr 18 (S₊∙ 5)) ∥₁
  nineteen-five = T.map Mark.chart roots

  twenty-six-three : T.∥ GroupEquiv (C 3) T₆.group ∥₁
  twenty-six-three = T.map Mark.six-three roots

  image-four : (x : fst A₄) → Period 2 A₅ (fst E₄ x)
  image-four x = sym (homPresℤ· E₄ x (pos 2)) ∙ T.rec (S.squash₂ _ _) (λ w →
    Mark.incoming w (pos 2 ℤ[ A₄ ]· x) (cong (pos 3 ℤ[ A₅ ]·_) (homPresℤ· E₄ x (pos 2))
      ∙ sym (multiply A₅ (fst E₄ x) 3 2) ∙ five (fst E₄ x))) roots

  double-three : (x : fst A₃) → isInKer E² x
  double-three x = sym (snd (inverse 2 15 1 7 refl) A₅ (fst E² x)
    (image-four (fst (iterate 16 2 1) x))) ∙ GroupStr.·IdR (snd A₅) _ ∙ double-fifteen x

  double-five : (x : fst A₅) → Period 3 A₅ x → isInKer E₆ (fst E₅ x)
  double-five x t = D.killed (fst E₅ x , send {n = 3} E₅ x t)
