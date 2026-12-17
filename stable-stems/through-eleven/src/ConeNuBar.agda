{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ConeNuBar where

private
  module ConeScale where
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
    open import LowProducts using (η; module Degree; module StableRight; unit-left; unit-right)
    open import SuspendedClasses using (up∙; normalize; compose)
    open import SuspensionComposition using (iterate)
    import SuspensionComposition as Iter

    open import Cubical.Data.Int.Base using (ℤ)
    open import Cubical.Data.Sigma using (_×_)
    open import SigmaSwap using (consecutive)
    open IsGroupHom
    η₁₃ = η 10
    C = PointedArrow.Cofiber (η 6)
    module B = PointedArrow η₁₃
    q = connecting∙ (fst (η 6))
    F = B.Cofiber

    -- The degree of qv annihilates η and therefore gives a self-map
    -- of S¹³ which extends over the cone on η₁₃.
    private
      S = S₊∙ 11
      D = π'Gr 10 S
      G = π'Gr 10 (S₊∙ 10)
      H = π'Gr 13 (S₊∙ 13)
      K = π'Gr 13 (S₊∙ 14)
      E = iterate 10 9 3
      h = StableRight.precompose 1 10 η₁₃ (S₊∙ 13)
      j = π'∘∙Hom 10 (η 7)

      Ext : ℤ → Type₀
      Ext r = T.∥ Σ[ b ∈ (F →∙ S₊∙ 13) ] ∣ up∙ 1 b ∘∙ up∙ 1 B.quotient ∣₂ ≡
          r ℤ[ K ]· ∣ idfun∙ (S₊∙ 14) ∣₂ ∥₁

      WithDegree : (S →∙ S) → Type₀
      WithDegree d = T.∥ Σ[ k ∈ ℤ ] Σ[ b ∈ (F →∙ S₊∙ 13) ]
        (∣ d ∣₂ ≡ k ℤ[ D ]· ∣ idfun∙ S ∣₂) ×
        (∣ up∙ 1 b ∘∙ up∙ 1 B.quotient ∣₂ ≡ k ℤ[ K ]· ∣ idfun∙ (S₊∙ 14) ∣₂) ∥₁

      module At (d : S →∙ S) (r : ℤ)
        (value : ∣ d ∣₂ ≡ r ℤ[ D ]· ∣ idfun∙ S ∣₂)
        (zero : η 7 ∘∙ d ≡ const∙ _ _) where
        w = up∙ 2 d

        abstract
          raw : r ℤ[ G ]· ∣ η 7 ∣₂ ≡ 1π' 11
          raw = sym (cong (r ℤ[ G ]·_) (unit-right (η 7)))
            ∙ sym (homPresℤ· j ∣ idfun∙ S ∣₂ r) ∙ cong (fst j) (sym value)
            ∙ cong ∣_∣₂ zero

          killed : ∣ w ∘∙ η₁₃ ∣₂ ≡ 1π' 14
          killed = cong (fst h) (Iter.Degree.preserves 10 2 d r value)
            ∙ homPresℤ· h ∣ idfun∙ (S₊∙ 13) ∣₂ r ∙ cong (r ℤ[ H ]·_) (unit-left η₁₃)
            ∙ sym (homPresℤ· E ∣ η 7 ∣₂ r) ∙ cong (fst E) raw ∙ pres1 (snd E)

          build : Ext r
          build = T.map (λ z → B.specified-extension w z ,
            cong ∣_∣₂ (sym (compose 1 (B.specified-extension w z) B.quotient)
              ∙ cong (up∙ 1) (B.specified-extension-codomain w z))
            ∙ Iter.Degree.preserves 10 3 d r value)
            (Iso.fun (ST.PathIdTrunc₀Iso {a = w ∘∙ η₁₃} {b = const∙ _ _}) killed)

          -- Keep the degree abstract while computing the two classes.
          -- In particular this lemma never evaluates a sphere chart.
          marked : WithDegree d
          marked = T.map (λ { (b , e) → r , b , value , e }) build

    module Scale (v : S →∙ C) where
      private
        d = q ∘∙ v
        abstract
          zero : η 7 ∘∙ d ≡ const∙ _ _
          zero = sym (∘∙-assoc (η 7) q v) ∙ cong (_∘∙ v) consecutive
            ∙ constantPointed≡ (const∙ _ _ ∘∙ v) refl

      abstract
        extend : WithDegree d
        extend = At.marked d (Degree.degree 10 d) (Degree.expand 10 d) zero

private
  module ConeSixth where
    -- The two η actions that meet the sixth stable stem in the cofiber
    -- sequence. The marked generator is ν² and both composites vanish.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Equiv using (invEq; secEq)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
    open import SuspendedClasses using (up∙; normalize)
    open import LowProducts using (η; η·ν²; ν²·η; module StableRight)
    open import MarkedSixth using (sixth-stem; sixth-stem-at-one)
    open import NuBar using (η₁₃)

    private
      open IsGroupHom
      left = π'∘∙Hom 15 (η 6)
      right = StableRight.precompose 1 12 (η 12) (S₊∙ 9)

      abstract
        right-zero : (x : π' 15 (S₊∙ 9)) → fst right x ≡ 1π' 16
        right-zero x =
          let e = fst (sixth-stem 1)
              P = λ y → fst right y ≡ 1π' 16
          in subst P (secEq e x) (ℤ/2-elim {A = λ b → P (fst e b)}
            (cong (fst right) (pres1 (snd (sixth-stem 1))) ∙ pres1 (snd right))
            (cong (fst right) (sixth-stem-at-one 1) ∙ ν²·η 0) (invEq e x))

        normalized : up∙ 2 η₁₃ ≡ η 12
        normalized = normalize 14 (up∙ 1 η₁₃) ∙ cong (suspMap 14) (normalize 13 η₁₃)

    abstract
      pre : (x : π' 15 (S₊∙ 9)) → ST.map (_∘∙ up∙ 2 η₁₃) x ≡ 1π' 16
      pre x = cong (λ u → ST.map (_∘∙ u) x) normalized ∙ right-zero x

      post : (x : π' 16 (S₊∙ 10)) → fst (π'∘∙Hom 15 (η 6)) x ≡ 1π' 16
      post x =
        let e = fst (sixth-stem 2)
            P = λ y → fst left y ≡ 1π' 16
        in subst P (secEq e x) (ℤ/2-elim {A = λ b → P (fst e b)}
          (cong (fst left) (pres1 (snd (sixth-stem 2))) ∙ pres1 (snd left))
          (cong (fst left) (sixth-stem-at-one 2) ∙ η·ν² 0) (invEq e x))

-- For every v : S¹¹ → Cη₉, v kills the suspension of ν̄. Compare
-- v composed with the extension of ν to a lift of ν composed with a
-- degree extension. The first map agrees on the bottom with the second,
-- while their difference on the top cell is detected by doubling.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Int.Base using (ℤ)
open import Cubical.Data.Sigma using (ΣPathP; _×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (suspFun∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
open import LowProducts using (η; module StableRight; unit-right; unit-left)
open import SuspendedClasses using (up∙; normalize; compose)
open import ConeNineDouble using (C; i; Di; cases; exists)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import Cubical.Foundations.HLevels using (isPropΠ)
import ConePair
import ConeNine
import PostDouble
import EtaConeKernel
import Toda

module Compute (ν₁₀ : S₊∙ 13 →∙ S₊∙ 10) (η₁₃ : S₊∙ 14 →∙ S₊∙ 13)
  (ν₁₄ : S₊∙ 17 →∙ S₊∙ 14) (ν̄ : π' 18 (S₊∙ 10))
  (member : Toda.Triple.InBracket ν₁₀ η₁₃ ν₁₄ ν̄) where
  private
    open IsGroupHom
    module A = ConeNine.On (η 6)
    open A using (q)
    module B = PointedArrow η₁₃
    module N = Toda.Triple ν₁₀ η₁₃ ν₁₄
    module LiftNu = Toda.Triple (idfun∙ (S₊∙ 9)) (η 6) ν₁₀
    F = B.Cofiber

    abstract
      lift-ν : T.∥ Σ[ V ∈ (S₊∙ 14 →∙ C) ] q ∘∙ V ≡ up∙ 1 ν₁₀ ∥₁
      lift-ν = T.map (λ p → LiftNu.coextension p ,
        cong (_∘∙ LiftNu.coextension p) (ΣPathP (funExt agree , refl)) ∙ LiftNu.lift p
          ∙ sym (normalize 12 ν₁₀))
        (Iso.fun (ST.PathIdTrunc₀Iso {a = η 6 ∘∙ ν₁₀} {b = const∙ _ _})
          (isContr→isProp (fourth-stem 3) _ _))
        where
        agree : (x : typ C) → fst q x ≡ fst LiftNu.projection x
        agree (P.inl tt) = refl
        agree (P.inr x) = refl
        agree (P.push x i) = refl

      torsion : (D : C →∙ S₊∙ 9) → Di D → (h : S₊∙ 18 →∙ S₊∙ 15) →
        (x : π' 16 C) → fst (π'∘∙Hom 15 D) x ≡ 1π' 16 →
        ST.map (_∘∙ up∙ 1 h) x ≡ 1π' 19
      torsion D di h x p = T.rec (ST.squash₂ _ _) (λ { (z , e) →
        cong (ST.map (_∘∙ up∙ 1 h)) (sym e) ∙ by z
          (cong (fst (π'∘∙Hom 15 D)) e ∙ p) }) (A.image 15 (1 , refl) x
            (isContr→isProp (fifth-stem 4) _ _))
        where
        by : (z : π' 16 (S₊∙ 9)) → fst (π'∘∙Hom 15 D) (fst (π'∘∙Hom 15 i) z) ≡ 1π' 16 →
          ST.map (_∘∙ up∙ 1 h) (fst (π'∘∙Hom 15 i) z) ≡ 1π' 19
        by = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → ST.squash₂ _ _))) λ a t →
          cong ∣_∣₂ (∘∙-assoc i a (up∙ 1 h))
          ∙ cong (fst (π'∘∙Hom 18 i)) (EtaConeKernel.torsion ∣ a ∣₂
            (sym (PostDouble.Range.action 7 0 ∣ a ∣₂)
              ∙ cong ∣_∣₂ (cong (_∘∙ a) (sym di) ∙ ∘∙-assoc D i a) ∙ t) h)
          ∙ pres1 (snd (π'∘∙Hom 18 i))

  Pre = (x : π' 15 (S₊∙ 9)) → ST.map (_∘∙ up∙ 2 η₁₃) x ≡ 1π' 16
  Post = (x : π' 16 (S₊∙ 10)) → fst (π'∘∙Hom 15 (η 6)) x ≡ 1π' 16

  private
    module Compare (pre : Pre) (post : Post) (v : S₊∙ 11 →∙ C)
      (k : ℤ)
      (low-d : ∣ q ∘∙ v ∣₂ ≡ k ℤ[ π'Gr 10 (S₊∙ 11) ]· ∣ idfun∙ (S₊∙ 11) ∣₂)
      (b : F →∙ S₊∙ 13)
      (deg : ∣ up∙ 1 b ∘∙ up∙ 1 B.quotient ∣₂ ≡
        k ℤ[ π'Gr 13 (S₊∙ 14) ]· ∣ idfun∙ (S₊∙ 14) ∣₂)
      (V : S₊∙ 14 →∙ C) (lifted : q ∘∙ V ≡ up∙ 1 ν₁₀)
      (D : C →∙ S₊∙ 9) (di : Di D) (p : N.Left) (r : N.Right) where
      U = N.extension p
      W = N.coextension r
      a = v ∘∙ up∙ 1 U
      l = V ∘∙ up∙ 1 b
      j = up∙ 1 B.quotient
      h = up∙ 1 ν₁₀
      pre-h = StableRight.precompose 3 6 h (S₊∙ 11)
      t = up∙ 1 (connecting∙ (fst η₁₃))

      abstract
        restrict : up∙ 1 U ∘∙ j ≡ h
        restrict = sym (compose 1 U B.quotient) ∙ cong (λ z → suspFun∙ z)
          (funExt (N.restrict p))

        low : ∣ a ∘∙ j ∣₂ ≡ ∣ l ∘∙ j ∣₂
        low = A.mono {∣ a ∘∙ j ∣₂} {∣ l ∘∙ j ∣₂}
          (cong ∣_∣₂ (cong (q ∘∙_) (∘∙-assoc v (up∙ 1 U) j ∙ cong (v ∘∙_) restrict)
            ∙ sym (∘∙-assoc q v h))
            ∙ cong (fst pre-h) low-d
            ∙ homPresℤ· pre-h ∣ idfun∙ (S₊∙ 11) ∣₂ k
            ∙ cong (k ℤ[ π'Gr 13 (S₊∙ 11) ]·_) (unit-left h)
            ∙ cong (k ℤ[ π'Gr 13 (S₊∙ 11) ]·_) (sym (unit-right h))
            ∙ sym (homPresℤ· (π'∘∙Hom 13 h) ∣ idfun∙ _ ∣₂ k)
            ∙ sym (cong ∣_∣₂ (cong (q ∘∙_) (∘∙-assoc V (up∙ 1 b) j)
              ∙ sym (∘∙-assoc q V (up∙ 1 b ∘∙ j))
              ∙ cong (_∘∙ (up∙ 1 b ∘∙ j)) lifted)
              ∙ cong (fst (π'∘∙Hom 13 h)) deg))

        on-first : ∣ D ∘∙ a ∣₂ ≡ ∣ const∙ _ _ ∣₂
        on-first with cases (D ∘∙ v)
        ... | inl z = cong ∣_∣₂ (sym (∘∙-assoc D v (up∙ 1 U)))
          ∙ cong (ST.map (_∘∙ up∙ 1 U)) z ∙ cong ∣_∣₂ (constantPointed≡ _ refl)
        ... | inr z = cong ∣_∣₂ (sym (∘∙-assoc D v (up∙ 1 U)))
          ∙ cong (ST.map (_∘∙ up∙ 1 U)) z ∙ cong ∣_∣₂ (∘∙-assoc (η 6) (η 7) (up∙ 1 U))
          ∙ T.rec (ST.squash₂ _ _) (λ { (x , e) →
            cong (ST.map (η 6 ∘∙_)) (sym e) ∙ vanish x })
            (ConePair.Restriction.factors η₁₃ (η 7 ∘∙ up∙ 1 U) (isContr→isProp (fourth-stem 4) _ _))
          where
          vanish : (x : π' 16 (S₊∙ 10)) → ST.map (η 6 ∘∙_) (ST.map (_∘∙ t) x) ≡ ∣ const∙ _ _ ∣₂
          vanish = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
            cong ∣_∣₂ (sym (∘∙-assoc (η 6) u t)) ∙ cong (ST.map (_∘∙ t)) (post ∣ u ∣₂)
            ∙ cong ∣_∣₂ (constantPointed≡ _ refl)

        on-second : ∣ D ∘∙ l ∣₂ ≡ ∣ const∙ _ _ ∣₂
        on-second = cong ∣_∣₂ (sym (∘∙-assoc D V (up∙ 1 b)))
          ∙ cong (ST.map (_∘∙ up∙ 1 b)) (isContr→isProp (fifth-stem 2) ∣ D ∘∙ V ∣₂ (1π' 14))
          ∙ cong ∣_∣₂ (constantPointed≡ _ refl)

        result : ∣ v ∘∙ up∙ 1 (U ∘∙ W) ∣₂ ≡ 1π' 19
        result = cong ∣_∣₂ (cong (v ∘∙_) (compose 1 U W)
            ∙ sym (∘∙-assoc v (up∙ 1 U) (up∙ 1 W)))
          ∙ ConePair.Compare.With.conclude η₁₃ D W a l low (on-first ∙ sym on-second)
            pre (torsion D di (connecting∙ (fst η₁₃) ∘∙ W))
          ∙ cong ∣_∣₂ (∘∙-assoc V (up∙ 1 b) (up∙ 1 W))
          ∙ cong (fst (π'∘∙Hom 18 V)) (isContr→isProp (fifth-stem 7)
              ∣ up∙ 1 b ∘∙ up∙ 1 W ∣₂ (1π' 19))
          ∙ pres1 (snd (π'∘∙Hom 18 V))

  abstract
    reduce : Pre → Post → (v : S₊∙ 11 →∙ C) →
      T.∥ Σ[ k ∈ ℤ ] Σ[ b ∈ (F →∙ S₊∙ 13) ]
        (∣ q ∘∙ v ∣₂ ≡ k ℤ[ π'Gr 10 (S₊∙ 11) ]· ∣ idfun∙ (S₊∙ 11) ∣₂) ×
        (∣ up∙ 1 b ∘∙ up∙ 1 B.quotient ∣₂ ≡ k ℤ[ π'Gr 13 (S₊∙ 14) ]· ∣ idfun∙ (S₊∙ 14) ∣₂) ∥₁ →
      fst (π'∘∙Hom 18 v) (fst (suspMapπ'Hom 17) ν̄) ≡ 1π' 19
    reduce pre post v ext = T.rec2 (ST.squash₂ _ _) (λ { (k , b , low-d , d) (V , e) →
      T.rec2 (ST.squash₂ _ _) (λ { (D , di) (p , r , u) →
        cong (fst (π'∘∙Hom 18 v)) (cong (fst (suspMapπ'Hom 17)) (sym u)
          ∙ cong ∣_∣₂ (sym (normalize 17 (N.extension p ∘∙ N.coextension r))))
        ∙ Compare.result pre post v k low-d b d V e D di p r }) exists member }) ext lift-ν

open import NuBar using (ν₁₀; η₁₃; ν₁₄; ν̄; member)

abstract
  finish : (v : S₊∙ 11 →∙ C) →
    fst (π'∘∙Hom 18 v) (fst (suspMapπ'Hom 17) ν̄) ≡ 1π' 19
  finish v = Compute.reduce ν₁₀ η₁₃ ν₁₄ ν̄ member ConeSixth.pre ConeSixth.post v
    (ConeScale.Scale.extend v)
