{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.JamesStage where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso; isoToIsEquiv; invIso)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; +-comm)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Susp using (toSuspPointed; north; south; merid)
open import Cubical.HITs.Wedge using (fold⋁)
open import Cubical.HITs.Join using (join; inl)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Group.SuspensionMap
  using (botᵣIso; hom-botᵣ; suspMapπ')
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
  using (makeIsGroupHom; compGroupHom; GroupIso→GroupHom; compGroupEquiv;
         GroupIso→GroupEquiv; BijectionIsoToGroupEquiv)
open import HopfKernel.JamesStage using (module Cell)
open import HopfKernel.AttachmentKernel using (post-surjective; post-injective)

-- Two comparisons for the Whitehead attachment J₂(Sᵈ).
-- The first is d-fold connectivity times three. The second compares
-- the attaching sphere with the fibre of the bottom inclusion.
module At (r : ℕ) where
  d = suc (suc r)
  s = suc (suc r + suc r)
  t = s + suc r
  X = S₊∙ d
  Y = S₊∙ (suc d)
  module J₂ = Cell (S₊∙ (suc r))

  stage : Pointed₀
  stage = J₂.C , P.inl tt

  private
    Z = join (S₊ (suc r)) (S₊ (suc r))
    z₀ : Z
    z₀ = inl (ptSn (suc r))

  bottom : X →∙ stage
  bottom = P.inr , sym (P.push z₀)
  module Q = π'LES bottom

  private
    two : isConnected 2 (fst X)
    two = isConnectedSubtr 2 (suc r) (subst (λ k → isConnected k (fst X))
      (+-comm 2 (suc r)) (sphereConnected d))
    module Read = J₂.LoopComparison d (sphereConnected d) two

  read : stage →∙ Ω Y
  read = Read.cell→Ω ,
    cong Read.cell→Ω (P.push z₀) ∙ Read.bottom-is-suspension-unit _ ∙ snd (toSuspPointed X)

  abstract
    read-connected : isConnectedFun (3 · d) (fst read)
    read-connected = Read.cell→Ω-connected

  private
    Z-connected : isConnected (suc s) Z
    Z-connected = isConnectedRetractFromIso _ (IsoSphereJoin (suc r) (suc r))
      (sphereConnected s)

    attach : Z → fst X
    attach = fold⋁ ∘ J₂.W

    attach-connected : isConnectedFun d attach
    attach-connected = isConnectedFunCancel' attach (λ _ → tt) d
      (isConnected→isConnectedFun _ (sphereConnected d))
      (isConnected→isConnectedFun _ (isConnectedSubtr d d (subst (λ k → isConnected k Z)
        solveℕ! Z-connected)))

    module Ex = BlakersMassey□ (λ (_ : Z) → tt) attach s (suc r)
      (isConnected→isConnectedFun _ Z-connected) attach-connected

    excision : Iso (Σ (Unit × fst X) Ex.PushoutPath×) (fst Q.fib)
    Iso.fun excision ((tt , x) , p) = x , sym p
    Iso.inv excision (x , p) = (tt , x) , sym p
    Iso.sec excision _ = refl
    Iso.ret excision _ = refl

    sphere = invIso (IsoSphereJoin (suc r) (suc r))

  rim : S₊∙ s →∙ Q.fib
  rim = Iso.fun excision ∘ Ex.toPullback ∘ Iso.fun sphere , refl

  abstract
    rim-connected : isConnectedFun t (fst rim)
    rim-connected = isConnectedComp _ _ _
      (isEquiv→isConnected _ (isoToIsEquiv excision) _)
      (isConnectedComp _ _ _ Ex.isConnected-toPullback
        (isEquiv→isConnected _ (isoToIsEquiv sphere) _))

  -- The reading map followed by ordinary sphere-loop adjunction.
  module InDegree (n : ℕ) where
    adj : GroupIso (π'Gr n (Ω Y)) (π'Gr (suc n) Y)
    fst adj = ST.setTruncIso (botᵣIso {A = X} (suc n))
    snd adj = makeIsGroupHom (ST.elim2 (λ _ _ → ST.isSetPathImplicit)
      λ f g → cong ST.∣_∣₂ (hom-botᵣ {A = X} n f g))

    realize : GroupHom (π'Gr n stage) (π'Gr (suc n) Y)
    realize = compGroupHom (π'∘∙Hom n read) (GroupIso→GroupHom adj)

    abstract
      realize-bottom : (x : π' (suc n) X)
        → fst realize (fst (Q.A→B n) x) ≡ suspMapπ' n x
      realize-bottom = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
        cong (Iso.fun (fst adj)) (cong ST.∣_∣₂
          (→∙Homogeneous≡ (isHomogeneousPath _ _)
            (funExt (λ z → Read.bottom-is-suspension-unit (fst f z)))
            ∙ refl {x = toSuspPointed X ∘∙ f}))
        ∙ cong ST.∣_∣₂ (ΣPathP (funExt (λ { north → refl ; south → refl
                                   ; (merid a i) → refl }) , refl))

      onto : suc n + 1 ≤ 3 · d → isSurjective realize
      onto conn y = PT.map (λ { (x , p) → x ,
          cong (Iso.fun (fst adj)) p ∙ Iso.sec (fst adj) y })
        (post-surjective n read (isConnectedFun≤ _ _ _ conn read-connected)
          (Iso.inv (fst adj) y))

    private
      comparison : suc n + 2 ≤ 3 · d → BijectionIso (π'Gr n stage) (π'Gr n (Ω Y))
      BijectionIso.fun (comparison conn) = π'∘∙Hom n read
      BijectionIso.inj (comparison conn) =
        post-injective n read (isConnectedFun≤ _ _ _ conn read-connected)
      BijectionIso.surj (comparison conn) = post-surjective n read
        (isConnectedFun≤ _ (suc n + 2) _ (1 , solveℕ!) (isConnectedFun≤ _ _ _ conn read-connected))

    equiv : suc n + 2 ≤ 3 · d → GroupEquiv (π'Gr n stage) (π'Gr (suc n) Y)
    equiv conn = compGroupEquiv (BijectionIsoToGroupEquiv (comparison conn))
      (GroupIso→GroupEquiv adj)

module Six = At 4
open Six public using (stage)
module Thirteen = Six.InDegree 12

equivalence : GroupEquiv (π'Gr 12 stage) (π'Gr 13 (S₊∙ 7))
equivalence = Thirteen.equiv (3 , refl)
