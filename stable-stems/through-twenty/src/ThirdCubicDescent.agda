{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdCubicDescent where

-- The fibre of H₃ lifts every 3-torsion element in π₁₇(S³).
-- Choose its bottom sphere above a fixed generator of π₆(S³)[3].
-- The top quotient has indivisible degree. Its comparison at 3
-- then realizes every lift by precomposition with this sphere.

open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; snotz)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ChosenCharts using (C; _⊕_)

private module ThirdCubicBoundary where
  -- The boundary π₁₇(S⁷) → π₁₅(F) is nonzero at 3. It hits the
  -- nonzero triple in the nine-torsion detected on S⁵, since the
  -- target of π₁₅(F) → π₁₆(S³) has exponent six.
  open import Cubical.Data.Sigma using (≡-×)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Relation.Nullary using (¬_)
  open import StemSeven.TorsionTransfer using (inverse)
  open import MultipleLift using (Divides)
  open import TorsionLifts using (kernel; nine; lift)
  open import ThreeByThree using (send; Period; Reflects)
  open import CyclicTests using (module Test)
  open IsGroupHom

  private
    module N = Chart 8 (C 9) idGroupEquiv using (detect; generator; period)
    module O = Chart 7 (C 8) idGroupEquiv using (period)
    module T₂ = Chart 1 (C 2) idGroupEquiv using (period)
    module T₃ = Chart 2 (C 3) idGroupEquiv using (generates; generator; period)
    module Test₃ = Test 2 (1 , tt) (1 , tt) using (module For)
    H = C 8 ⊕ C 2 ⊕ C 3
    module C₂ = GroupStr (snd (C 2))
    module C₈ = GroupStr (snd (C 8))
    module C₃ = GroupStr (snd (C 3))
    module C₉ = GroupStr (snd (C 9))
    open import Cubical.Data.Nat using (_·_)

    abstract
      extend : {A : Group₀} (m n : ℕ) (x : fst A) → Period n A x → Period (m · n) A x
      extend {A} m n x a = multiply A x m n ∙ cong (pos m ℤ[ A ]·_) a ∙ rUnitℤ· A (pos m)

      kill : {A : Group₀} (i k j : ℕ) (x : fst A) → Period 3 A x → Period i A x →
        k · i ≡ suc (j · 3) → x ≡ GroupStr.1g (snd A)
      kill {A} i k j x u v e = sym (snd (inverse 3 i k j e) A x u)
        ∙ cong (pos k ℤ[ A ]·_) v ∙ rUnitℤ· A (pos k)

    right : GroupHom (C 3) H
    fst right x = C₈.1g , C₂.1g , x
    snd right = makeIsGroupHom (λ _ _ → ≡-× (sym (C₈.·IdR _)) (≡-× (sym (C₂.·IdR _)) refl))

    abstract
      axis : (x : fst H) → Period 3 H x → fst right (snd (snd x)) ≡ x
      axis (a , b , c) p = ≡-× (sym (kill {C 8} 8 2 5 a (cong fst p) (O.period a) refl))
        (≡-× (sym (kill {C 2} 2 2 1 b (cong fst (cong snd p)) (T₂.period b) refl)) refl)

      eight : (x : fst H) → fst right (pos 8 ℤ[ C 3 ]· snd (snd x)) ≡ pos 8 ℤ[ H ]· x
      eight (a , b , c) = ≡-× (sym (O.period a)) (≡-× (sym (extend {C 2} 4 2 b (T₂.period b))) refl)

    module Detect {D B : Group₀} (e : GroupEquiv H B) (d : GroupHom B D) (v : fst D)
      (a : Period 3 D v) (nz : ¬ (v ≡ GroupStr.1g (snd D))) (m : isInIm d v) where
      private
        module D = GroupStr (snd D)
        module B = GroupStr (snd B)
        f = GroupEquiv→GroupHom e
        r = compGroupHom (compGroupHom right f) d
        back = GroupEquiv→GroupHom (invGroupEquiv e)
        abstract
          nonzero : ¬ (isInKer r (1 , tt))
          nonzero p = nz (T.rec (D.is-set v D.1g)
            (λ { (w , t) → kill {D} 8 2 5 v a
              (cong (pos 8 ℤ[ D ]·_) (sym t ∙ cong (fst d) (sym (secEq (fst e) w)))
                ∙ sym (homPresℤ· (compGroupHom f d) (fst back w) (pos 8))
                ∙ cong (fst (compGroupHom f d)) (sym (eight (fst back w)))
                ∙ zero (pos 8 ℤ[ C 3 ]· snd (snd (fst back w)))) refl }) m)
            where
            zero : (x : fst (C 3)) → isInKer r x
            zero x = cong (fst r) (sym (T₃.generates x)) ∙ homPresℤ· r T₃.generator (pos (fst x))
              ∙ cong (pos (fst x) ℤ[ D ]·_) p ∙ rUnitℤ· D (pos (fst x))

      abstract
        reflects : Reflects 3 d
        reflects y u t = sym path ∙ cong (fst (compGroupHom right f))
          (Test₃.For.mono tt r nonzero nonzero (cong (fst d) path ∙ t ∙ sym (pres1 (snd r))))
          ∙ pres1 (snd (compGroupHom right f))
          where
          path : fst (compGroupHom right f) (snd (snd (fst back y))) ≡ y
          path = cong (fst f) (axis (fst back y) (send {n = 3} back y u)) ∙ secEq (fst e) y

    module AtNine {X D Y : Group₀} (p : GroupHom Y (C 9)) (g : fst Y) (t : Period 9 Y g)
      (eq : fst p g ≡ N.generator) (h : GroupHom X Y) (k : GroupHom X D)
      (u : Divides 9 h) (w : Divides 9 k) where
      private
        module D = GroupStr (snd D)
        q = compGroupHom h p

      abstract
        exists : T.∥ Σ[ x ∈ fst D ] Σ[ t ∈ Period 9 D x ] ¬ Period 3 D x ∥₁
        exists = T.map (λ { (z , a , b) → fst k z , send {n = 9} k z a , nonzero z (cong (fst p) b ∙ eq) })
          (lift h 9 u g t)
          where
          nonzero : (z : fst X) → fst q z ≡ N.generator → ¬ Period 3 D (fst k z)
          nonzero z b t = snotz (N.detect 3 (T.rec (C₉.is-set _ _) (λ { (y , c) →
            cong (pos 3 ℤ[ C 9 ]·_) (sym b) ∙ sym (homPresℤ· q z (pos 3))
            ∙ cong (fst q) (sym c) ∙ homPresℤ· q y (pos 9) ∙ N.period _ })
            (kernel k 9 w (pos 3 ℤ[ X ]· z) (homPresℤ· k z (pos 3) ∙ t))))

  module Sequence {X Y D A B : Group₀}
      (b : GroupEquiv (C 8 ⊕ C 2 ⊕ C 3) B)
      (a : GroupEquiv (C 2 ⊕ C 3) A)
      (y : GroupEquiv ((C 8 ⊕ C 2) ⊕ C 9) Y)
      (q : GroupHom X Y) (k : GroupHom X D) (u : Divides 3 q) (w : Divides 3 k)
      (d : GroupHom B D) (f : GroupHom D A)
      (exact : (x : fst D) → isInKer f x → isInIm d x) where
    private
      module A = GroupStr (snd A)
      module B = GroupStr (snd B)
      p = GroupEquiv→GroupHom (invGroupEquiv y)
      r : GroupHom ((C 8 ⊕ C 2) ⊕ C 9) (C 9)
      r = snd , makeIsGroupHom (λ _ _ → refl)

      abstract
        six : (x : fst A) → Period 6 A x
        six x = subst (Period 6 A) (secEq (fst a) x) (send {n = 6} (GroupEquiv→GroupHom a)
          (invEq (fst a) x) (≡-× (extend {C 2} 3 2 _ (T₂.period _)) (extend {C 3} 2 3 _ (T₃.period _))))

        image : (v : fst D) → Period 9 D v → isInIm d (pos 3 ℤ[ D ]· v)
        image v t = exact _ (homPresℤ· f v (pos 3) ∙ kill {A} 2 2 1 (pos 3 ℤ[ A ]· fst f v)
          (sym (multiply A (fst f v) 3 3) ∙ send {n = 9} f v t)
          (sym (multiply A (fst f v) 2 3) ∙ six (fst f v)) refl)

        distinct : T.∥ Σ[ x ∈ fst D ] Σ[ t ∈ Period 9 D x ] ¬ Period 3 D x ∥₁
        distinct = AtNine.exists (compGroupHom p r) (fst (fst y) gen)
          (send {n = 9} (GroupEquiv→GroupHom y) gen
            (≡-× (rUnitℤ· (C 8 ⊕ C 2) (pos 9)) (N.period _)))
          (cong snd (Cubical.Foundations.Equiv.retEq (fst y) gen))
          q k (nine q u) (nine k w)
          where
          gen : fst ((C 8 ⊕ C 2) ⊕ C 9)
          gen = (C₈.1g , C₂.1g) , N.generator

    abstract
      inject : Reflects 3 d
      inject x v t = T.rec (B.is-set _ _) (λ { (z , s , n) →
        Detect.reflects b d (pos 3 ℤ[ D ]· z) (sym (multiply D z 3 3) ∙ s) n
          (image z s) x v t }) distinct

open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (_×_; ≡-×)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm)
open import StemSeven.TorsionTransfer using (inverse)
open import PrimeTransfer using (Reduced)
open import ThreeByThree using (send; Period)
open import SevenFibreHopf using (module Adj)
open import ThirdCubicInvariant using (James)
open import ThirdCubicBridge using (Bridge)
open import PrimitiveDegree using (Primitive)
module D = ThirdCubicBoundary
import TorsionLifts as L
open IsGroupHom

Y = Ω (S₊∙ 3)
Z = Ω (S₊∙ 7)
G = π'Gr 16 (S₊∙ 3)
W = π'Gr 15 (S₊∙ 5)
R = π'Gr 4 Y
module Three = Adj (S₊∙ 2)
module Seven = Adj (S₊∙ 6)

Word : fst G → Type₀
Word x = T.∥ Σ[ a ∈ (S₊∙ 5 →∙ Y) ] Σ[ z ∈ fst W ] Period 3 R S.∣ a ∣₂ × Period 27 W z ×
  (fst (Three.up 15) (fst (π'∘∙Hom 15 a) z) ≡ x) ∥₁

record Charts : Type₀ where
  field
    six-three : GroupEquiv (C 12) (π'Gr 5 (S₊∙ 3))
    sixteen-three : GroupEquiv (C 2 ⊕ C 3) (π'Gr 15 (S₊∙ 3))
    fifteen-five : GroupEquiv ((C 8 ⊕ C 2) ⊕ C 9) (π'Gr 14 (S₊∙ 5))
    seventeen-seven : GroupEquiv (C 8 ⊕ C 2 ⊕ C 3) (π'Gr 16 (S₊∙ 7))
    eighteen-seven : GroupEquiv (C 2 ⊕ C 504) (π'Gr 17 (S₊∙ 7))
    reduced : Reduced 3 G

private
  module Two = Chart 1 (C 2) idGroupEquiv using (period)
  module Large = Chart 503 (C 504) idGroupEquiv using (period)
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

    bound : (e : GroupEquiv (C 2 ⊕ C 504) (π'Gr 16 Z)) →
      (x : π' 17 Z) → Period 504 (π'Gr 16 Z) x
    bound = product {C 2} {C 504} {π'Gr 16 Z} 504 (even 252) Large.period

module Given (c : Charts) where
  open Charts c
  e = compGroupEquiv six-three (GroupIso→GroupEquiv (invGroupIso (Three.adj 4)))
  private module Axis = Chart 11 R e
  α = pos 4 ℤ[ R ]· Axis.generator
  abstract
    three : Period 3 R α
    three = sym (multiply R Axis.generator 3 4) ∙ Axis.period _

    indivisible : Primitive R α
    indivisible y p = snotz (Axis.detect 16 (multiply R Axis.generator 4 4
      ∙ cong (pos 4 ℤ[ R ]·_) p ∙ sym (multiply R y 4 3) ∙ Axis.period y))

  module At (h : James) (s : Bridge h) where
    open Bridge s
    private
      module Test = D.Sequence
        (compGroupEquiv seventeen-seven (GroupIso→GroupEquiv (invGroupIso (Seven.adj 15))))
        (compGroupEquiv sixteen-three (GroupIso→GroupEquiv (invGroupIso (Three.adj 14))))
        fifteen-five (π'∘∙Hom 14 q) (π'∘∙Hom 14 k) (to-sphere 11) (to-fibre 11 1 refl)
        (F.B→fib 14) (F.fib→A 14) (F.Ker-fib→A⊂Im-B→fib 14)
    module Next = L.Bound (F.B→fib 15) (F.fib→A 15) (F.Ker-fib→A⊂Im-B→fib 15)
      3 9 56 (inverse 3 56 2 37 refl)
      (bound (compGroupEquiv eighteen-seven (GroupIso→GroupEquiv (invGroupIso (Seven.adj 16)))))
      using (raise)

    Q = π'∘∙Hom 15 q
    K = π'∘∙Hom 15 k
    g = compGroupHom (π'∘∙Hom 4 k) (F.fib→A 4)
    f = compGroupHom K (compGroupHom (F.fib→A 15) (Three.up 15))
    compare = L.Read.agree Q (π'-comm 14 {A = X}) (to-sphere 12) f reduced
    abstract
      first : (x : π' 16 Y) → Period 3 (π'Gr 15 Y) x → L.Lift 27 (F.fib→A 15) x
      first x r = Next.raise x r (F.Ker-A→B⊂Im-fib→A 15 x
        (Test.inject (fst (F.A→B 15) x) (send {n = 3} (F.A→B 15) x r)
          (F.Im-A→B⊂Ker-B→fib 14 _ T.∣ x , refl ∣₁)))

      cover : (x : fst G) → Period 3 G x → L.Lift 27 f x
      cover x r = T.rec T.squash₁ (λ { (v , t , p) → T.map
        (λ { (z , a , b) → z , a , cong (fst (Three.up 15)) (cong (fst (F.fib→A 15)) b ∙ p)
          ∙ Iso.sec (fst (Three.adj 15)) x })
        (L.lift K 27 (L.cubic K (to-fibre 12 0 refl)) v t) })
        (first (fst (Three.down 15) x) (send {n = 3} (Three.down 15) x r))

    module Generator (u : S₊∙ 5 →∙ X) (p : fst g S.∣ u ∣₂ ≡ α) where
      a : S₊∙ 5 →∙ Y
      a = (fst , refl) ∘∙ (k ∘∙ u)
      l = π'∘∙Hom 15 u
      d = π'∘∙Hom 15 (q ∘∙ u)
      abstract
        unit : Primitive (π'Gr 4 (S₊∙ 5)) S.∣ q ∘∙ u ∣₂
        unit = PrimitiveDegree.Along.project g (π'∘∙Hom 4 q) (to-sphere 1)
          S.∣ u ∣₂ (subst (Primitive R) (sym p) indivisible)

        right : (z : fst W) → fst Q (fst l z) ≡ fst d z
        right = S.elim (λ _ → S.isSetPathImplicit) λ v → cong S.∣_∣₂ (sym (∘∙-assoc q u v))

        left : (z : fst W) → fst (Three.up 15) (fst (π'∘∙Hom 15 a) z) ≡ fst f (fst l z)
        left = S.elim (λ _ → S.isSetPathImplicit) λ v → cong (fst (Three.up 15)) (cong S.∣_∣₂
          (∘∙-assoc (fst , refl) (k ∘∙ u) v ∙ cong ((fst , refl) ∘∙_) (∘∙-assoc k u v)))

        factor : (v : π' 16 X) → Period 27 (π'Gr 15 X) v → Word (fst f v)
        factor v t = T.map (λ { (z , o , e) → a , z , subst (Period 3 R) (sym p) three , o ,
          left z ∙ compare (fst l z) v (send {n = 27} l z o) t (right z ∙ e) })
          (L.lift d 27 (L.cubic d (PrimitiveDegree.Sphere.divide 0 (q ∘∙ u) 12 unit))
            (fst Q v) (send {n = 27} Q v t))

    abstract
      read : (v : π' 16 X) → Period 27 (π'Gr 15 X) v → Word (fst f v)
      read v t = T.rec T.squash₁ (λ { (w , a) → use w a }) (onto α)
        where
        use : (w : π' 5 X) → fst g w ≡ α → Word (fst f v)
        use = S.elim (λ _ → isProp→isSet (isPropΠ (λ _ → T.squash₁))) λ u p →
          Generator.factor u p v t

      lift : (x : fst G) → Period 3 G x → Word x
      lift x r = T.rec T.squash₁ (λ { (v , t , p) → subst Word p (read v t) }) (cover x r)

  abstract
    lift : (x : fst G) → Period 3 G x → Word x
    lift x r = T.rec T.squash₁ (λ { (h , a) →
      T.rec T.squash₁ (λ s → At.lift h s x r) (ThirdCubicBridge.exists h a) }) ThirdCubicInvariant.exists
