{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfKernel.Brunerie where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Path
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Int.Base using (ℤ ; pos)
open import Cubical.Data.Unit
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout
open import Cubical.HITs.Susp
open import Cubical.HITs.Join
open import Cubical.HITs.Wedge
open import Cubical.HITs.Sn
open import Cubical.HITs.Sn.Multiplication
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.Whitehead
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_ ; homPresℤ· ; rUnitℤ·ℤ ; rUnitℤ·)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ≅ℤ ; πₙ'Sⁿ≅ℤ-idfun∙)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import HopfKernel.JamesStage
open import HopfKernel.AttachmentKernel

-- The parameter is two below the dimension of the target sphere.
module Critical (r : ℕ) where
  d = suc (suc r)
  n = suc r + suc r
  X = S₊∙ d
  module Model = Cell (S₊∙ (suc r))

  w = [ idfun∙ X ∣ idfun∙ X ]
  module Att = Attachment n X
    (isConnectedSubtr 3 r (subst (λ k → isConnected k (fst X))
      (+-comm 3 r) (sphereConnected d))) (fst w)

  w∙ : (fst w , refl) ≡ w
  w∙ = ΣPathP (refl , rUnit refl)

  private
    tojoin = sphere→Join (suc r) (suc r)
    pre = [_∣_]-pre {n = suc r} {m = suc r} (idfun∙ X) (idfun∙ X)
    fold-to-pre : (x : join (S₊ (suc r)) (S₊ (suc r)))
      → fold⋁ (Model.W x) ≡ fst pre x
    fold-to-pre (inl x) = refl
    fold-to-pre (inr x) = refl
    fold-to-pre (push a b i) j = helper j i
      where
      helper : cong (fold⋁ ∘ Model.W) (push a b) ≡ (σS b ∙ refl) ∙ σS a ∙ refl
      helper = cong-∙∙ fold⋁ _ _ _ ∙ doubleCompPath≡compPath _ _ _
        ∙ cong₂ _∙_ (rUnit _) (sym (lUnit (σS a)) ∙ rUnit (σS a))

    C≃C : Att.C ≃ Model.C
    C≃C = pushoutEquiv _ _ _ _
      (isoToEquiv (invIso (IsoSphereJoin (suc r) (suc r))))
      (idEquiv Unit) (idEquiv (fst X)) refl
      (funExt (λ s → sym (fold-to-pre (tojoin s))))

    conn₂ = isConnectedSubtr 2 (suc r) (subst (λ k → isConnected k (fst X))
                    (+-comm 2 (suc r)) (sphereConnected d))
    module Adj = Model.LoopComparison d (sphereConnected d) conn₂

    k : Att.C → fst (Ω (Susp∙ (fst X)))
    k = Adj.cell→Ω ∘ fst C≃C

    kconn : isConnectedFun (suc n + 2) k
    kconn = isConnectedFun≤ _ _ _ (suc r , solveℕ!)
      (isConnectedComp _ _ _ Adj.cell→Ω-connected
        (isEquiv→isConnected _ (snd C≃C) _))

    u = toSuspPointed X
    k∙ : (Att.C , inl tt) →∙ Ω (Susp∙ (fst X))
    k∙ = k , cong k (push (ptSn (suc n))) ∙ Adj.bottom-is-suspension-unit _ ∙ snd u

    to-loop : (x : π' (suc n) X)
      → fst (π'∘∙Hom n k∙) (fst (π'∘∙Hom n Att.bottom) x) ≡ fst (π'∘∙Hom n u) x
    to-loop = ST.elim (λ _ → ST.isSetPathImplicit)
      (λ g → cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _)
        (funExt (λ s → Adj.bottom-is-suspension-unit (fst g s)))))

    adjIso = ST.setTruncIso (botᵣIso {A = X} (suc n))
    susp-and-adjoint : (x : π' (suc n) X)
      → Iso.fun adjIso (fst (π'∘∙Hom n u) x) ≡ suspMapπ' n x
    susp-and-adjoint = ST.elim (λ _ → ST.isSetPathImplicit)
      (λ f → cong ST.∣_∣₂ (ΣPathP (funExt (λ { north → refl ; south → refl
                                  ; (merid a i) → refl }) , refl)))

    null-unit : (x : π' (suc n) X) → isInKer (suspMapπ'Hom n) x
      → isInKer (π'∘∙Hom n u) x
    null-unit x null = sym (Iso.ret adjIso _) ∙ cong (Iso.inv adjIso)
      (susp-and-adjoint x ∙ null ∙ sym (IsGroupHom.pres1 (snd (suspMapπ'Hom n)))
         ∙ sym (susp-and-adjoint _)) ∙ Iso.ret adjIso _
      ∙ IsGroupHom.pres1 (snd (π'∘∙Hom n u))

  kernel-generated-by-square : (x : π' (suc n) X)
    → isInKer (suspMapπ'Hom n) x → isInIm (π'∘∙Hom n w) x
  kernel-generated-by-square x null =
    subst (λ v → isInIm (π'∘∙Hom n v) x) w∙
      (Att.kernel-from-attaching-sphere x
        (post-injective n k∙ kconn _ (to-loop x ∙ null-unit x null)))

  G = π'Gr n X
  GΣ = π'Gr (suc n) (Susp∙ (fst X))
  square : fst G
  square = ST.∣ w ∣₂
  E = suspMapπ'Hom {A = X} n

  square-suspends-to-zero : isInKer E square
  square-suspends-to-zero =
    sym (susp-and-adjoint square)
    ∙ cong (Iso.fun adjIso) (cong ST.∣_∣₂ pointed-null
        ∙ sym (IsGroupHom.pres1 (snd (π'∘∙Hom n u))))
    ∙ susp-and-adjoint (GroupStr.1g (snd G)) ∙ IsGroupHom.pres1 (snd E)
    where
    pointed-null : u ∘∙ w ≡ const∙ _ _
    pointed-null = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ s →
      sym (Adj.bottom-is-suspension-unit (fst w s)) ∙ cong k (sym (push s)) ∙ snd k∙)

  IsMultiple : fst G → Type₀
  IsMultiple x = PT.∥ Σ[ z ∈ ℤ ] (z ℤ[ G ]· square) ≡ x ∥₁

  private
    Domain = π'Gr n (S₊∙ (suc n))
    generator : fst Domain
    generator = ST.∣ idfun∙ _ ∣₂
    deg = fst (πₙ'Sⁿ≅ℤ n)
    deg-hom : GroupHom Domain ℤGroup
    deg-hom = Iso.fun deg , snd (πₙ'Sⁿ≅ℤ n)

    degree-decomposition : (a : fst Domain) → ((Iso.fun deg a) ℤ[ Domain ]· generator) ≡ a
    degree-decomposition a = sym (Iso.ret deg (z ℤ[ Domain ]· generator)) ∙ cong (Iso.inv deg)
      (homPresℤ· deg-hom generator z
       ∙ cong (z ℤ[ ℤGroup ]·_) (πₙ'Sⁿ≅ℤ-idfun∙ n) ∙ rUnitℤ·ℤ z) ∙ Iso.ret deg a
      where z = Iso.fun deg a

    column = π'∘∙Hom n w
    one-to-square : fst column generator ≡ square
    one-to-square = cong ST.∣_∣₂ (∘∙-idˡ w)

  kernel→multiple : (x : fst G) → isInKer E x → IsMultiple x
  kernel→multiple x null = PT.map (λ { (a , p) → Iso.fun deg a ,
      cong (Iso.fun deg a ℤ[ G ]·_) (sym one-to-square)
      ∙ sym (homPresℤ· column generator (Iso.fun deg a))
      ∙ cong (fst column) (degree-decomposition a) ∙ p })
    (kernel-generated-by-square x null)

  multiple→kernel : (x : fst G) → IsMultiple x → isInKer E x
  multiple→kernel x = PT.rec (ST.squash₂ _ _)
    λ { (z , p) → cong (fst E) (sym p)
          ∙ homPresℤ· E square z ∙ cong (z ℤ[ GΣ ]·_) square-suspends-to-zero
          ∙ rUnitℤ· GΣ z }

  private
    difference : (m k : ℕ) → ((m + k) ∸ m) ≡ k
    difference zero k = refl
    difference (suc m) k = difference m k

  suspension-onto : isSurjective E
  suspension-onto = ST.elim (λ _ → isProp→isSet PT.squash₁) (λ g →
    PT.map (λ { (a , p) → ST.∣ a ∣₂ , cong ST.∣_∣₂ p })
      (isConnectedSuc→isSurjection (subst (λ j → isConnectedFun j (suspMap {A = X} n))
       (cong (_∸ n) sum-index ∙ difference n 1)
       (isConnectedSuspMap n (suc r))) g))
    where
    sum-index : suc r + suc (suc r) ≡ n + 1
    sum-index = solveℕ!

module Quaternionic = Critical 2
module Octonionic = Critical 6

