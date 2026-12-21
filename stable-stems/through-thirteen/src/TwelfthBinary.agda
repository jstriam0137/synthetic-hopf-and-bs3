{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthBinary where

-- The James kernel in the twelfth diagonal on S³. An odd multiple
-- of a 2-primary class can be lifted through the James fibre with
-- 2-power period. We can then remove the odd multiple in the image.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (ℕ; zero; suc; _^_; _·_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; bot□)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import SevenFibreHopf using (module Adj)
open import SuspensionComposition using (iterate)
open import ThreeByThree using (send; Period)
open import BinaryExponent using (cancel; commute)
open import FibreCohomology using (down)
import JamesTest
import ThirdJamesMark
import JamesConnectivity
import LoopCancellation
import EtaAdjointBoundary
import ElevenLowExponent
import TwelfthJamesColumn
import TwelfthEta
import TwelfthQuaternion as Q
import TwelfthLower
import JamesOddLower
import StemSeven.RimRunJames as Pairs
open IsGroupHom

private
  module Odd {U V : Group₀} (f : GroupHom U V) (r : ℕ) where
    module A = GroupStr (snd U)
    module B = GroupStr (snd V)
    m = suc (r · 2)
    abstract
      remove : (k : ℕ) (x : fst V) → Period (2 ^ k) V x →
        isInIm f (pos m ℤ[ V ]· x) → isInIm f x
      remove zero x p q = T.∣ A.1g , pres1 (snd f) ∙ sym p ∙ B.·IdR x ∣₁
      remove (suc k) x p q = T.rec T.squash₁ (λ { (v , t) → T.map
        (λ { (u , e) →
          let w = pos r ℤ[ U ]· u
              y = pos (r · 2) ℤ[ V ]· x
              s = homPresℤ· f u (pos r) ∙ cong (pos r ℤ[ V ]·_) e ∙ sym (multiply V x r 2)
          in v A.· A.inv w , pres· (snd f) v (A.inv w)
            ∙ cong₂ B._·_ t (presinv (snd f) w ∙ cong B.inv s)
            ∙ sym (B.·Assoc x y (B.inv y)) ∙ cong (x B.·_) (B.·InvR y) ∙ B.·IdR x })
        (remove k _ (commute V (2 ^ k) 2 x ∙ sym (multiply V x 2 (2 ^ k)) ∙ p)
          T.∣ pos 2 ℤ[ U ]· v , homPresℤ· f v (pos 2) ∙ cong (pos 2 ℤ[ V ]·_) t
            ∙ commute V 2 m x ∣₁) }) q

D = π'Gr 14 (S₊∙ 3)
E = suspMapπ'Hom {A = S₊∙ 2} 13
fourfold = iterate 14 2 4

module On (h : JamesTest.James) (p : JamesTest.Agreement h) where
  module M = TwelfthJamesColumn.On h p
  module F = M.F
  module G = M.G
  H = ThirdJamesMark.L.H h 13
  private
    module A = Adj (S₊∙ 2) 13
    module B = Adj (S₊∙ 4) 13
    module Boundary = EtaAdjointBoundary.On {X = S₊∙ 5} h
    module C = LoopCancellation.For G.fib (JamesConnectivity.On.connected-four h p) 11
      (λ Z two → down Z 14 (M.acyclic Z two))
    X = π'Gr 13 F.fib
    W = π'Gr 12 G.fib
    R = π'Gr 13 (Ω (S₊∙ 3))
    j = F.fib→A 13
    i = G.A→B 13
    d = G.B→fib 12

    abstract
      triangle : (a : π' 14 (S₊∙ 2)) → fst E a ≡ fst A.up (fst j (fst i a))
      triangle = S.elim (λ _ → S.isSetPathImplicit) λ u →
          cong S.∣_∣₂ (bot□ {A = S₊∙ 2} 13 u)
          ∙ cong (fst A.up) (cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

      kernel : (v : fst X) → isInKer j v → Period 504 X v
      kernel v q = T.rec (S.squash₂ _ _) (λ { (z , r) →
        cong (pos 504 ℤ[ X ]·_) (sym r) ∙ send {n = 504} (Boundary.δ 13) z
          (ElevenLowExponent.five z) }) (Boundary.exact 13 v q)

      factor : (k : ℕ) (v : fst X) → Period (2 ^ k) R (fst j v) →
        isInIm i (pos 63 ℤ[ X ]· v)
      factor k v q = G.Ker-B→fib⊂Im-A→B 12 _ (cancel {G = W} C.cancel k _
        (sym (homPresℤ· d _ (pos (2 ^ k))) ∙ cong (fst d) (commute X (2 ^ k) 63 v)
          ∙ cancel {G = W} C.cancel 3 _ (send {n = 8} d _
            (sym (multiply X (pos (2 ^ k) ℤ[ X ]· v) 8 63) ∙ kernel _
              (homPresℤ· j v (pos (2 ^ k)) ∙ q)))))

  abstract
    desuspend : (k : ℕ) (x : fst D) → Period (2 ^ k) D x → isInKer H x → isInIm E x
    desuspend k x r q = Odd.remove E 31 k x r (T.rec T.squash₁ (λ { (v , t) → T.map
      (λ { (a , s) → a , triangle a ∙ cong (fst A.up) (cong (fst j) s
          ∙ homPresℤ· j v (pos 63) ∙ cong (pos 63 ℤ[ R ]·_) t)
        ∙ homPresℤ· A.up (fst A.down x) (pos 63) ∙ cong (pos 63 ℤ[ D ]·_) (Iso.sec (fst A.adj) x) })
      (factor k v (cong (pos (2 ^ k) ℤ[ R ]·_) t ∙ send {n = 2 ^ k} A.down x r)) })
      (F.Ker-A→B⊂Im-fib→A 13 (fst A.down x)
        (isoFunInjective (fst B.adj) _ _ (q ∙ sym (pres1 (snd B.up))))))

    vanishes : (k : ℕ) (x : fst D) → Period (2 ^ k) D x → isInKer H x → isInKer fourfold x
    vanishes k x r q = T.rec (S.squash₂ _ _) (λ { (v , t) →
      cong (fst fourfold) (sym t) ∙ TwelfthEta.zero v }) (desuspend k x r q)

    -- H₂ has target π₁₅(S⁵), of exponent 72. Its kernel is killed
    -- by E⁴ here, so the 2-primary image has exponent at most eight.
    eight : (k : ℕ) (x : fst D) → Period (2 ^ k) D x → Period 8 TwelfthLower.AtSix.C (fst fourfold x)
    eight k x r = sym (homPresℤ· fourfold x (pos 8)) ∙ T.rec (S.squash₂ _ _)
      (λ { (v , t) → cong (fst fourfold) (sym t) ∙ TwelfthEta.zero v })
      (Odd.remove E 4 k (pos 8 ℤ[ D ]· x) (BinaryExponent.times D 8 (2 ^ k) x r)
        (desuspend k _ (BinaryExponent.times D 9 (2 ^ k) _ (BinaryExponent.times D 8 (2 ^ k) x r))
          (cong (fst H) (sym (multiply D x 9 8)) ∙ homPresℤ· H x (pos 72)
            ∙ JamesOddLower.period (fst H x))))

open TwelfthLower.AtSix using (A; C; double)

abstract
  exponent : (k : ℕ) (x : fst A) → Period (2 ^ k) A x → Period 8 C (fst double x)
  exponent k x r = T.rec2 (S.squash₂ _ _)
    (λ { (h , p) (u , t , a) → cong (pos 8 ℤ[ C ]·_) (sym a) ∙ On.eight h p (suc k) u t })
    Pairs.extension (Q.reduce k x r)

-- On 2-primary inputs the image from S⁵ is exactly the image from S³.
-- Two sources of James values with known zero suspension are arbitrary
-- composites through S⁶ and right products with η₁₄.
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Homotopy.Group.Base using (π'-comm; π'∘∙Hom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StemSeven.TorsionTransfer using (module Torsion)
open import SuspensionComposition using (raise; module Post)
open import MuProduct using (module Right)
open import LowProducts using (η)
import MuClassification as Mu
import SixClassification as Six
import TenthSuspensions

BinaryZero : {U : Group₀} → GroupHom U C → Type₀
BinaryZero {U} f = (k : ℕ) (x : fst U) → Period (2 ^ k) U x → isInKer f x

abstract
  criterion : BinaryZero double ≡ BinaryZero fourfold
  criterion = hPropExt {A = BinaryZero double} {B = BinaryZero fourfold}
    (isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → S.squash₂ _ _)
    (isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → S.squash₂ _ _)
    (λ z k x t → z k _ (send {n = 2 ^ k} (iterate 14 2 2) x t))
    (λ z k x t → T.rec (S.squash₂ _ _) (λ { (v , r , p) → sym p ∙ z (suc k) v r })
      (Q.reduce k x t))

private
  module X = GroupStr (snd D)
  module Y = GroupStr (snd C)
  module B₅ = GroupStr (snd (TenthSuspensions.A 5))
  module Eta = Right (S₊∙ 3) 11
  scale = Torsion.scale D (π'-comm 13 {A = S₊∙ 3})
  abstract
    right : (v : π' 14 (S₊∙ 3)) → isInKer fourfold (fst Eta.by-η v)
    right = S.elim (λ _ → S.isSetPathImplicit) λ g →
      Post.natural 14 13 2 g 4 S.∣ η 11 ∣₂ ∙ TwelfthEta.right-zero S.∣ g ∣₂

    two : (x : fst Six.A₆) → Period 2 Six.A₆ x
    two x = let e = fst Six.suspension in
      subst (Period 2 Six.A₆) (secEq e x)
        (send {n = 2} (GroupEquiv→GroupHom Six.suspension) (invEq e x) (Mu.Five.exponent _))

module Composites (f : S₊∙ 6 →∙ S₊∙ 3) (v : fst Six.A₆) (y : π' 14 (S₊∙ 3)) where
  private
    g = π'∘∙Hom 14 f
    a = fst g v
    b = fst Eta.by-η y
  value : fst D
  value = a X.· b

  abstract
    period : Period 2 D value
    period = pres· (snd (scale 2)) a b ∙ cong₂ X._·_ (send {n = 2} g v (two v)) (Eta.twice y)
      ∙ X.·IdL _

    killed : isInKer fourfold value
    killed = pres· (snd fourfold) a b ∙ cong₂ Y._·_
      (Post.natural 14 5 2 f 4 v ∙ Q.product (raise 5 2 4 f) (fst (iterate 14 5 4) v))
      (right y) ∙ Y.·IdL _

module Compare (h : JamesTest.James) (p : JamesTest.Agreement h) where
  open On h p using (H; vanishes)
  private
    abstract
      enlarge : (k : ℕ) (a : fst D) → Period 2 D a → Period (2 ^ suc k) D a
      enlarge k a t = multiply D a 2 (2 ^ k) ∙ sym (BinaryExponent.commute D (2 ^ k) 2 a)
        ∙ cong (pos (2 ^ k) ℤ[ D ]·_) t ∙ Cubical.Algebra.Group.ZAction.rUnitℤ· D (pos (2 ^ k))
  abstract
    same : (k : ℕ) (x z : fst D) → Period (2 ^ k) D x → Period 2 D z →
      fst H x ≡ fst H z → fst fourfold x ≡ fst fourfold z
    same k x z r t q = GroupTheory.·CancelR C (Y.inv (fst fourfold z))
      (sym (pres· (snd fourfold) x (X.inv z)
        ∙ cong (fst fourfold x Y.·_) (presinv (snd fourfold) z))
       ∙ vanishes (suc k) (x X.· X.inv z) power kernel ∙ sym (Y.·InvR _))
      where
      kernel : isInKer H (x X.· X.inv z)
      kernel = pres· (snd H) x (X.inv z) ∙ cong₂ B₅._·_ q (presinv (snd H) z) ∙ B₅.·InvR _
      power : Period (2 ^ suc k) D (x X.· X.inv z)
      power = pres· (snd (scale (2 ^ suc k))) x (X.inv z)
        ∙ cong₂ X._·_ (multiply D x 2 (2 ^ k) ∙ cong (pos 2 ℤ[ D ]·_) r
          ∙ Cubical.Algebra.Group.ZAction.rUnitℤ· D (pos 2))
          (presinv (snd (scale (2 ^ suc k))) z ∙ cong X.inv (enlarge k z t))
        ∙ X.·InvR _

  Realized : fst D → Type₀
  Realized x = T.∥ Σ[ f ∈ (S₊∙ 6 →∙ S₊∙ 3) ] Σ[ v ∈ fst Six.A₆ ] Σ[ y ∈ π' 14 (S₊∙ 3) ]
    fst H x ≡ fst H (Composites.value f v y) ∥₁

  abstract
    sufficient : ((k : ℕ) (x : fst D) → Period (2 ^ k) D x → Realized x) → BinaryZero double
    sufficient test = transport (sym criterion) (λ k x t → T.rec (S.squash₂ _ _)
      (λ { (f , v , y , q) → same k x _ t (Composites.period f v y) q ∙ Composites.killed f v y })
      (test k x t))
