{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenthFromFive where

-- The binary upper bound applies to the whole 2-primary subgroup.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import StemThree.TwoPrimaryReadout using (multiply)

private module FourteenthOddBound where
  -- The right axis is corrected by descent in degree 12. This
  -- removes the factor five in the finite exponent of the quotient.
  open import Cubical.Foundations.Pointed
  open import Cubical.Homotopy.Connected using (isConnectedFun→isConnected; isConnectedFunCancel; isConnectedFunSubtr; isConnected→isConnectedFun; isConnectedSubtr)
  open import Cubical.HITs.Sn using (sphereConnected)
  open import Cubical.Data.Unit using (tt)
  open import SuspendedClasses using (pointed)
  open import RimShift using (G; E₄; module V; F; J₂; module Hi; Adjust; correct)
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Sigma using (≡-×)
  open import Cubical.Data.Nat.Base using (ℕ)
  open import Cubical.HITs.Sn using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm)
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.DirProd using (DirProd)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInIm)
  open import Cubical.Algebra.Group.MorphismProperties using (idGroupEquiv; makeIsGroupHom; GroupEquiv→GroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemSeven.Cyclic120 using (module Chart)
  open import StemSeven.TorsionTransfer using (module Torsion)
  open import StemSeven.JamesReading using (module M)
  open import ThreeByThree using (send; Period)
  open import TenthComplete using (module Lower)
  open Lower using (P; seventeen-seven)
  import RimWedge as W
  import FibreSeventeen
  import RimPairConnected
  open IsGroupHom

  private
    C = ℤGroup/_
    δ = Hi.δ
    scale = Torsion.scale W.V (π'-comm 15 {A = W.W}) 24
    module A = GroupStr (snd W.V)
    module B = GroupStr (snd F)
    module Z = GroupStr (snd G)

    abstract
      lift-period : {A : Group₀} (x : fst A) (m n : ℕ) → Period n A x →
        Period (Cubical.Data.Nat.Base._·_ m n) A x
      lift-period {A} x m n p = multiply A x m n ∙ cong (pos m ℤ[ A ]·_) p ∙ rUnitℤ· A (pos m)

      product : (A B : Group₀) (n : ℕ) (u : fst A) (v : fst B)
        → Period n A u → Period n B v → Period n (DirProd A B) (u , v)
      product A B n u v p q =
        let f : GroupHom (DirProd A B) A
            f = fst , makeIsGroupHom (λ _ _ → refl)
            g : GroupHom (DirProd A B) B
            g = snd , makeIsGroupHom (λ _ _ → refl)
        in ≡-× (homPresℤ· f (u , v) (pos n) ∙ p) (homPresℤ· g (u , v) (pos n) ∙ q)

      seven : (x : fst W.H) → Period 24 W.H x
      seven x = T.rec (ST.squash₂ _ _) (λ e →
        let y = invEq (fst e) x in
        (cong (pos 24 ℤ[ W.H ]·_) (sym (secEq (fst e) x))
          ∙ sym (homPresℤ· (GroupEquiv→GroupHom e) y (pos 24)) ∙ cong (fst (fst e)) (small y) ∙ pres1 (snd e))) seventeen-seven
        where
        small : (v : fst P) → Period 24 P v
        small (i , j , k) = product (C 8) (DirProd (C 2) (C 3)) 24 i (j , k)
          (lift-period {C 8} i 3 8 (Chart.period 7 (C 8) idGroupEquiv i))
          (product (C 2) (C 3) 24 j k
            (lift-period {C 2} j 12 2 (Chart.period 1 (C 2) idGroupEquiv j))
            (lift-period {C 3} k 8 3 (Chart.period 2 (C 3) idGroupEquiv k)))

      wedge : (x : fst W.V) →
        pos 24 ℤ[ W.V ]· x ≡ pos 24 ℤ[ W.V ]· fst W.j (fst W.other x)
      wedge x = multiply W.V x 12 2 ∙ cong (pos 12 ℤ[ W.V ]·_) (W.split x)
        ∙ sym (multiply W.V (W.v x) 12 2)
        ∙ pres· (snd scale) (fst W.i (fst W.forget x)) (fst W.j (fst W.other x))
        ∙ cong (A._· fst scale (fst W.j (fst W.other x)))
          (send {n = 24} W.i _ (seven (fst W.forget x))) ∙ A.·IdL _

    module At (v : S₊∙ 10 →∙ M.Q.fib) where
      h = π'∘∙Hom 16 (RimPairConnected.Pair.f v)
      abstract
        same : (x : π' 17 (S₊∙ 10)) → fst h (fst W.j x) ≡ fst (π'∘∙Hom 16 v) x
        same = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
          pointed (isConnectedFun→isConnected 3 (isConnectedFunCancel (fst M.rim) (λ _ → tt) 2
            (isConnectedFunSubtr 2 8 _ M.rim-connected)
            (isConnected→isConnectedFun 3 (isConnectedSubtr 3 5 (sphereConnected 7))))) _ _ refl

        shift : (x : fst W.V) → Adjust (pos 24 ℤ[ F ]· fst h x)
        shift x = subst Adjust (sym (sym (homPresℤ· h x (pos 24)) ∙ cong (fst h) (wedge x)
          ∙ homPresℤ· h _ (pos 24) ∙ cong (pos 24 ℤ[ F ]·_) (same (fst W.other x))))
          (correct v (fst W.other x))

    module X = GroupStr (snd J₂)
    module Y = GroupStr (snd (π'Gr 17 (S₊∙ 4)))
    twice = Torsion.scale G (π'-comm 17 {A = S₊∙ 5}) 2

    abstract
      fibre : (x : fst F) → Adjust (pos 24 ℤ[ F ]· (pos 8 ℤ[ F ]· x))
      fibre x = T.rec T.squash₁ (λ { (v , t) → T.rec T.squash₁
        (λ { (u , p) → subst (λ y → Adjust (pos 24 ℤ[ F ]· y)) p (At.shift v u) }) (t x) })
        FibreSeventeen.cover

      together : (x y : fst J₂) → fst δ y ≡ fst δ x →
        isInIm E₄ (fst twice (fst V.realize y)) → isInIm E₄ (fst twice (fst V.realize x))
      together x y p t = T.rec T.squash₁ (λ { (a , q) → T.map
        (λ { (z , r) → (pos 2 ℤ[ π'Gr 17 (S₊∙ 4) ]· a) Y.· z ,
          pres· (snd E₄) _ _ ∙ cong₂ Z._·_
            (homPresℤ· E₄ a (pos 2) ∙ cong (fst twice) (sym (V.realize-bottom a) ∙ cong (fst V.realize) q)) r
            ∙ sym (pres· (snd twice) _ _) ∙ cong (fst twice)
              (sym (pres· (snd V.realize) _ _) ∙ cong (fst V.realize)
                (sym (X.·Assoc x (X.inv y) y) ∙ cong (x X.·_) (X.·InvL y) ∙ X.·IdR x)) }) t })
        (Hi.exact (x X.· X.inv y) (pres· (snd δ) _ _
          ∙ cong (fst δ x B.·_) (presinv (snd δ) y ∙ cong B.inv p) ∙ B.·InvR _))

  abstract
    descend : (x : π' 18 M.stage) → isInIm E₄
      (pos 128 ℤ[ G ]· (pos 3 ℤ[ G ]· fst V.realize x))
    descend x = T.rec T.squash₁ (λ { (z , p , q) → subst (isInIm E₄) last
      (together y z (p ∙ sym edge) q) }) (fibre (fst δ x))
      where
      y : fst J₂
      y = pos 24 ℤ[ J₂ ]· (pos 8 ℤ[ J₂ ]· x)
      edge : fst δ y ≡ pos 24 ℤ[ F ]· (pos 8 ℤ[ F ]· fst δ x)
      edge = homPresℤ· δ _ (pos 24) ∙ cong (pos 24 ℤ[ F ]·_) (homPresℤ· δ x (pos 8))
      last : fst twice (fst V.realize y) ≡ pos 128 ℤ[ G ]· (pos 3 ℤ[ G ]· fst V.realize x)
      last = cong (fst twice) (cong (fst V.realize) (sym (multiply J₂ x 24 8))
        ∙ homPresℤ· V.realize x (pos 192))
        ∙ sym (multiply G (fst V.realize x) 2 192) ∙ multiply G (fst V.realize x) 128 3

open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (isInIm)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.FiniteFamilyBound using (Bound)
open import ThreeByThree using (Period)
open import FourteenthUpper using (from-five)
open import FourteenthDescent using (Stable)
open import FifthImageCancellation using (from-four)
open import FourteenthBottom using (twice; realized)
open import SuspensionComposition using (iterate)
open import StemSeven.TorsionTransfer using (inverse)
import FourteenQuaternionicAxis as Axis
open import FourteenQuaternionicAxis using (νd)
open import FourteenCircleThree using (three)
open import FifthJamesDescent using (C; E)
open import FourteenthPrimaryBound using (module Primary; module Transfer; module Lower)

import FourteenthBinaryChart as Chart

private
  module A = GroupStr (snd Stable)
  module Line = Axis.Via (Primary.scale 3) three using (cases)

abstract
  triple : (x : fst C) → isInIm E (pos 3 ℤ[ C ]· x)
  triple = Transfer.descend 7 1 FourteenthOddBound.descend

module Binary = Lower 1 triple using (exponent; from-bottom; upper)
module Classified = Chart.At 1 triple

abstract
  binary-upper : Bound 8 Primary.Part
  binary-upper = Binary.upper

  binary-exponent : (x : fst Stable) → Primary.Binary x → Period 4 Stable x
  binary-exponent = Binary.exponent

  marked : isInIm from-five νd
  marked = T.map (λ { (v , t) → fst (iterate 17 3 1) v , t }) realized

  ninth : (x : fst C) → T.∥ (pos 9 ℤ[ Stable ]· fst from-five x ≡ A.1g)
    ⊎ (pos 9 ℤ[ Stable ]· fst from-five x ≡ νd) ∥₁
  ninth x = T.map (λ { (v , t) → Sum.map (path v t ∙_)
    (λ q → path v t ∙ q ∙ cong (νd A.·_) twice ∙ A.·IdR _) (Line.cases v) }) (Binary.from-bottom x)
    where
    path : (v : π' 18 (S₊∙ 4)) → fst from-four v ≡ pos 3 ℤ[ Stable ]· fst from-five x →
      pos 9 ℤ[ Stable ]· fst from-five x ≡ pos 3 ℤ[ Stable ]· fst from-four v
    path v t = multiply Stable (fst from-five x) 3 3 ∙ cong (pos 3 ℤ[ Stable ]·_) (sym t)

  binary-image : (x : fst C) → Primary.Binary (fst from-five x) →
    T.∥ (fst from-five x ≡ A.1g) ⊎ (fst from-five x ≡ νd) ∥₁
  binary-image x b = T.map (Sum.map (eq ∙_) (eq ∙_)) (ninth x)
    where
    eq : fst from-five x ≡ pos 9 ℤ[ Stable ]· fst from-five x
    eq = sym (snd (inverse 4 9 1 2 refl) Stable (fst from-five x) (binary-exponent _ b))
      ∙ A.·IdR _
