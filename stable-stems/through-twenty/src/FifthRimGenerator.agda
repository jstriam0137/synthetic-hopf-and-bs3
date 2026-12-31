{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthRimGenerator where

-- The seventh stem on the right axis controls the image of the
-- connecting morphism after removing powers of two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Homotopy.Connected using (isConnectedFun→isConnected; isConnectedFunCancel; isConnectedFunSubtr; isConnected→isConnectedFun; isConnectedSubtr)
open import Cubical.HITs.Sn using (sphereConnected; S₊∙)
open import Cubical.Data.Unit using (tt)
open import SuspendedClasses using (pointed)
open import RimShift using (F; J₂; module Hi)
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemSeven.JamesReading using (module M)
open import StemThree.TwoPrimaryReadout using (multiply)
open import MarkedSeventh using (seventh-stem)
open import ThreeByThree using (send; Period)
import RimWedge as W
import FibreSeventeen
import RimPairConnected
import RimPairProjection
import RimSeventeen as P
import RimTenComposite
open IsGroupHom
open Hi using (δ)

K = π'Gr 16 (S₊∙ 10)
module Seven = Chart 239 K (seventh-stem 1)
σ = Seven.generator
Index : fst K → ℕ
Index x = fst (invEq (fst (seventh-stem 1)) x)

module At (v : S₊∙ 10 →∙ M.Q.fib) where
  private
    module A = GroupStr (snd W.V)
    module B = GroupStr (snd F)
    module R = RimPairProjection.On v
    scale = Torsion.scale W.V (π'-comm 15 {A = W.W}) 32
    h = π'∘∙Hom 16 (RimPairConnected.Pair.f v)
    p = M.Q.fib→A 16
    w : S₊∙ 10 →∙ S₊∙ 4
    w = (λ x → fst (fst v x)) , cong fst (snd v)
    t = π'∘∙Hom 16 v
    s = Torsion.scale F (π'-comm 15 {A = M.Q.fib}) 32
  axis = compGroupHom t s

  private
    abstract
      same : (x : fst K) → fst h (fst W.j x) ≡ fst t x
      same = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        pointed (isConnectedFun→isConnected 3 (isConnectedFunCancel (fst M.rim) (λ _ → tt) 2
          (isConnectedFunSubtr 2 8 _ M.rim-connected)
          (isConnected→isConnectedFun 3 (isConnectedSubtr 3 5 (sphereConnected 7))))) _ _ refl

      projection : (x : fst K) → fst p (fst t x) ≡ fst (π'∘∙Hom 16 w) x
      projection = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        pointed (isConnectedSubtr 3 2 (sphereConnected 4)) _ _ refl

      left : (x : fst W.V) → isInKer R.read x → Period 32 W.H (fst W.forget x)
      left x k = multiply W.H (fst W.forget x) 2 16
        ∙ P.kernel _ (cong (fst P.top) (sym (R.projection x)
          ∙ cong (pos 16 ℤ[ P.G ]·_) k ∙ rUnitℤ· P.G (pos 16)) ∙ pres1 (snd P.top))

      right : (x : fst W.V) → isInKer R.read x →
        fst s (fst h x) ≡ fst axis (fst W.other x)
      right x k = sym (homPresℤ· h x (pos 32)) ∙ cong (fst h)
        (multiply W.V x 16 2 ∙ cong (pos 16 ℤ[ W.V ]·_) (W.split x)
        ∙ sym (multiply W.V (W.v x) 16 2)
        ∙ pres· (snd scale) (fst W.i (fst W.forget x)) (fst W.j (fst W.other x))
        ∙ cong (A._· fst scale (fst W.j (fst W.other x)))
          (send {n = 32} W.i _ (left x k)) ∙ A.·IdL _)
        ∙ homPresℤ· h _ (pos 32) ∙ cong (fst s) (same (fst W.other x))

  abstract
    lift-axis : (x : fst K) → isInIm δ (fst axis x)
    lift-axis x = Hi.exact-next _ (homPresℤ· p _ (pos 32)
      ∙ multiply P.G (fst p (fst t x)) 4 8
      ∙ cong (pos 4 ℤ[ P.G ]·_) (cong (pos 8 ℤ[ P.G ]·_) (projection x)
        ∙ RimTenComposite.composite w x) ∙ rUnitℤ· P.G (pos 4))

    generates : FibreSeventeen.Covers v → (x : fst J₂) →
      T.∥ Σ[ n ∈ ℕ ] (pos n ℤ[ F ]· fst axis σ ≡ fst δ (pos 256 ℤ[ J₂ ]· x)) ∥₁
    generates c x = T.map (λ { (u , q) → Index (fst W.other u) ,
      sym (homPresℤ· axis σ (pos (Index (fst W.other u))))
      ∙ cong (fst axis) (Seven.generates (fst W.other u))
      ∙ sym (right u (cong (fst p) q ∙ homPresℤ· p _ (pos 8)
        ∙ cong (pos 8 ℤ[ P.G ]·_) (Hi.zero x) ∙ rUnitℤ· P.G (pos 8)))
      ∙ cong (fst s) q ∙ sym (multiply F (fst δ x) 32 8)
      ∙ sym (homPresℤ· δ x (pos 256)) }) (c (fst δ x))
