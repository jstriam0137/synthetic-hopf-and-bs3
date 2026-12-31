{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimProjectionBound where

-- The two consequences of the wedge calculation. At 18 a projected
-- suspension forces binary torsion already in the relative fibre.
-- At 19 the whole image of the projection is binary.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import ThirdProductDeath using (Kills)
open import RimSpheres using (Bounds)

private module RimProjectedArms where
  -- For maps S⁷ ∨ S¹⁰ → S⁴, the degree-19 mixed product is zero
  -- and only a binary summand survives on the right. In degree 18
  -- only the S⁷ arm is needed after doubling.
  open import Cubical.Foundations.Isomorphism using (Iso; invIso; isoToEquiv)
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
  open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
  open import Cubical.HITs.Susp using (north)
  open import Cubical.HITs.Wedge using (fold⋁)
  open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom; π'-comm; π'Iso)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemSeven.TorsionTransfer using (module Torsion)
  open import StemSeven.CircleExponents using (Exponent)
  open import CellObstruction using (pointed)
  open import DesuspendPowers using (down)
  open import RimArmKernel using (W; L; R; Top; attach; module Eighteen; module Nineteen)
  import StemSeven.JamesStage as Stage
  import CofibrePowers as B
  import HopfKernel.AttachmentKernel
  import Cubical.Homotopy.Connected
  open IsGroupHom

  private
    module A = Stage.At 8
    module J = A.InDegree 18
    G = π'Gr 18 (S₊∙ 4)

    module Calc where
      right : Bounds → Kills (S₊∙ 9) → (t : S₊∙ 10 →∙ S₊∙ 4)
        (x : π' 19 (S₊∙ 10)) → pos 2 ℤ[ G ]· fst (π'∘∙Hom 18 t) x ≡ 1π' 19
      right b sq t x = sym (homPresℤ· h x (pos 2)) ∙ T.rec (S.squash₂ _ _) (λ { (v , p) →
        cong (fst h) (sym p) ∙ T.rec (S.squash₂ _ _) (λ { (u , l) → cong (fst h ∘ fst g) (sym l) ∙ zero u })
          (HopfKernel.AttachmentKernel.post-surjective 18 A.rim
            (Cubical.Homotopy.Connected.isConnectedFunSubtr 20 8 _ A.rim-connected) v) })
        (A.Q.Ker-A→B⊂Im-fib→A 18 _ (homPresℤ· (A.Q.A→B 18) x (pos 2) ∙ powers _))
        where
        h = π'∘∙Hom 18 t
        g = A.Q.fib→A 18
        zero : (u : π' 19 (S₊∙ 19)) → isInKer h (fst g (fst (π'∘∙Hom 18 A.rim) u))
        zero = S.elim (λ _ → S.isSetPathImplicit) λ f →
          pointed (t ∘∙ ((fst , refl) ∘∙ (A.rim ∘∙ f)))
            (sq (fst t ∘ fold⋁) (Iso.inv (IsoSphereJoin 9 9) ∘ fst f))

        powers : Exponent 2 (π'Gr 18 A.stage)
        powers = B.onto (GroupEquiv→GroupHom e) 2
          (down 12 10 19 2 (sphereConnected 11) (0 , refl) (Bounds.nine b) north)
          (λ x → T.∣ invEq (fst e) x , secEq (fst e) x ∣₁)
          where
          e = Cubical.Algebra.Group.MorphismProperties.invGroupEquiv (J.equiv (9 , refl))

      top : Bounds → Exponent 2 (π'Gr 17 Top)
      top b = B.onto (GroupEquiv→GroupHom e) 2
        (down 14 15 17 2 (sphereConnected 16) (12 , refl) (Bounds.two b) north)
        (λ x → T.∣ invEq (fst e) x , secEq (fst e) x ∣₁)
        where
        e = π'Iso {A = S₊∙ 16} {B = Top} 17 (isoToEquiv (invIso (IsoSphereJoin 6 9)) , refl)

    open Calc

  module Lower {Y : Pointed₀} (h : W →∙ Y) where
    private
      module E = Eighteen
      A₁₈ = π'Gr 17 Y
      h₁₈ = π'∘∙Hom 17 h
      f = compGroupHom h₁₈ (Torsion.scale A₁₈ (π'-comm 16 {A = Y}) 2)
    abstract
      eighteen : Bounds → (x : fst E.V) → fst f x ≡ fst f (fst E.i (fst E.left x))
      eighteen b = E.For.reduce f
        (B.projects (compGroupHom E.j h₁₈) 2
          (down 14 9 17 2 (sphereConnected 10) (0 , refl) (Bounds.eight b) north))
        (B.projects (compGroupHom E.cross h₁₈) 2 (top b))

  module Upper (h : W →∙ S₊∙ 4) where
    private
      module N = Nineteen
      h₁₉ = π'∘∙Hom 18 h
      g = compGroupHom h₁₉ (Torsion.scale G (π'-comm 17 {A = S₊∙ 4}) 2)
    abstract
      nineteen : Bounds → isContr (π' 19 (S₊∙ 7)) → Kills (S₊∙ 6) → Kills (S₊∙ 9) →
        (x : fst N.V) → isInKer g x
      nineteen b seven mix sq x = N.For.reduce g arm cross x
        ∙ cong (fst g ∘ fst N.i) (isContr→isProp seven _ (1π' 19))
        ∙ pres1 (snd (compGroupHom N.i g))
        where
        arm : (z : π' 19 (S₊∙ 10)) → isInKer g (fst N.j z)
        arm = S.elim (λ _ → S.isSetPathImplicit) λ z →
          cong (pos 2 ℤ[ G ]·_) (cong S.∣_∣₂ (sym (∘∙-assoc h R z))) ∙ right b sq (h ∘∙ R) S.∣ z ∣₂
        cross : (z : π' 19 Top) → isInKer g (fst N.cross z)
        cross = S.elim (λ _ → S.isSetPathImplicit) λ z →
          cong (pos 2 ℤ[ G ]·_) (pointed (h ∘∙ (attach ∘∙ z)) (mix (fst h) (fst z))) ∙ rUnitℤ· G (pos 2)

open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.Homotopy.Connected
open import Cubical.Data.Unit using (tt)
import SuspendedClasses
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; isSurjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.JamesReading using (module M)
open import StemThree.TwoPrimaryReadout using (multiply)
open import RimArmKernel using (W; L; module Eighteen)

import RimProjectionDegree

module A = RimProjectionDegree.On 16
F = M.Q.fib
p : F →∙ S₊∙ 4
p = fst , refl
X = π'Gr 17 F
Y = π'Gr 18 (S₊∙ 4)
proj = M.Q.fib→A 17

record Witness (h : W →∙ F) : Type₀ where
  field
    left : fst (h ∘∙ L) ≡ fst M.rim
    low : (x : π' 18 F) → isInIm (π'∘∙Hom 17 h) (pos 16 ℤ[ X ]· x)
    high : (x : π' 19 F) → isInIm (π'∘∙Hom 18 h) (pos 128 ℤ[ π'Gr 18 F ]· x)

module At (h : W →∙ F) (e : Witness h) (b : Bounds) where
  private
    module E = Eighteen
    f = π'∘∙Hom 17 h
    r = π'∘∙Hom 17 M.rim
    high = π'∘∙Hom 18 h
    q = M.Q.fib→A 18
    G = π'Gr 17 (S₊∙ 4)
    module V = RimProjectedArms.Upper (p ∘∙ h)

    abstract
      arm : (z : π' 18 (S₊∙ 7)) → fst f (fst E.i z) ≡ fst r z
      arm = S.elim (λ _ → S.isSetPathImplicit) λ u →
        SuspendedClasses.pointed (isConnectedSubtr 3 5
          (isConnectedFun→isConnected 8
            (isConnectedFunCancel (fst M.rim) (λ _ → tt) 7
              (isConnectedFunSubtr 7 3 _ M.rim-connected)
              (isConnected→isConnectedFun 8 (sphereConnected 7)))))
         _ _ (cong (_∘ fst u) (Witness.left e))

      factor : (x : fst X) → isInIm r (pos 32 ℤ[ X ]· x)
      factor x = T.map (λ { (v , t) → pos 2 ℤ[ A.B ]· fst E.left v ,
        homPresℤ· r _ (pos 2) ∙ cong (pos 2 ℤ[ X ]·_) (sym (arm _))
        ∙ sym (RimProjectedArms.Lower.eighteen h b v) ∙ cong (pos 2 ℤ[ X ]·_) t
        ∙ sym (multiply X x 2 16) }) (Witness.low e x)

      project : (z : fst A.B) → fst proj (fst r z) ≡ fst A.post z
      project = S.elim (λ _ → S.isSetPathImplicit) λ u →
        cong S.∣_∣₂ (sym (∘∙-assoc p M.rim u))

  abstract
    eighteen : isSurjective A.rise → (x : fst X) → isInIm A.E (fst proj x) →
      pos 64 ℤ[ X ]· x ≡ 1π' 18
    eighteen onto x im = T.rec (S.squash₂ _ _) (λ { (u , l) → multiply X x 2 32
      ∙ cong (pos 2 ℤ[ X ]·_) (sym l) ∙ sym (homPresℤ· r u (pos 2))
      ∙ cong (fst r) (A.kernel onto u (T.map (λ { (z , t) →
        pos 32 ℤ[ π'Gr 16 (S₊∙ 3) ]· z , homPresℤ· A.E z (pos 32)
        ∙ cong (pos 32 ℤ[ G ]·_) t ∙ sym (homPresℤ· proj x (pos 32))
        ∙ cong (fst proj) (sym l) ∙ project u }) im))
      ∙ IsGroupHom.pres1 (snd r) }) (factor x)

    nineteen : isContr (π' 19 (S₊∙ 7)) → Kills (S₊∙ 6) → Kills (S₊∙ 9) →
      (x : π' 19 F) → pos 256 ℤ[ Y ]· fst q x ≡ 1π' 19
    nineteen seven mix sq x = T.rec (S.squash₂ _ _) (λ { (u , l) → multiply Y (fst q x) 2 128
      ∙ cong (pos 2 ℤ[ Y ]·_) (sym (homPresℤ· q x (pos 128))
        ∙ cong (fst q) (sym l) ∙ compare u) ∙ V.nineteen b seven mix sq u }) (Witness.high e x)
      where
      compare : (u : π' 19 W) → fst q (fst high u) ≡ fst (π'∘∙Hom 18 (p ∘∙ h)) u
      compare = S.elim (λ _ → S.isSetPathImplicit) λ v → cong S.∣_∣₂ (sym (∘∙-assoc p h v))
