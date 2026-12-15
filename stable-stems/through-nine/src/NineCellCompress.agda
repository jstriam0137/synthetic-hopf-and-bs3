{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineCellCompress where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; idEquiv; invEquiv; invEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int using (ℤ; pos; negsuc; abs)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (Susp; Susp∙; suspFun; north; south; merid; congSuspEquiv)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; isConnectedSuspMap)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·-negsuc)
open import Cubical.Foundations.GroupoidLaws using (lCancel)
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣIso)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StemSeven.NineRunExcision using (module BM)
open import StemSeven.ProjectiveExtension using (L; module Sphere)
open import StemSeven.SphereAction using (module Read; plus; scale)
open import StemSeven.MooreJamesCell using (R)
open import SuspendedClasses using (pointed)
import NineCellReflection as Reflection

A = π'Gr 11 (S₊∙ 3)

module On {X : Type₀} (i : X → R) (cx : isConnected 4 X) (ci : isConnectedFun 11 i) where
  private
    open IsGroupHom
    module M = BM 3 10 11 i cx ci (1 , refl)
    Q = P.cofib∙ i
    c : isConnected 12 (typ Q)
    c = isConnectedCofib 10 ci
    module S = Reflection.On Q c P.inr
    module G = GroupStr (snd A)

  Reaches : fst A → Type₀
  Reaches x = T.∥ Σ[ v ∈ (S₊ 11 → X) ] Sphere.value 10 (fst ∘ i ∘ v) ≡ x ∥₁

  private
    module At (r : R) where
      B : Pointed₀
      B = R , r
      U = π'Gr 10 B
      module H = GroupStr (snd U)
      V = π'Gr 10 (typ Q , P.inr r)
      module K = GroupStr (snd V)
      proj : B →∙ (typ Q , P.inr r)
      proj = P.inr , refl
      q = π'∘∙Hom 10 proj
      underlying : R → L
      underlying (x , _) = x
      open Read.Along 10 B underlying

      abstract
        through : (z : fst U) → fst q z ≡ K.1g → Reaches (fst read z)
        through = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) λ u eq →
          T.rec T.squash₁ (λ p → Tr.rec T.squash₁ (λ a → T.map
            (λ { (v , t) → v , cong (Sphere.value 10) (cong (fst ∘_) t) ∙ natural u })
            (M.pull (fst u) (λ x → cong (λ z → fst z x) p ∙ a)))
            (fst (isConnectedPath 1 (isConnectedSubtr 2 10 c) (P.inr r) (P.inl tt))))
          (Iso.fun (ST.PathIdTrunc₀Iso {a = proj ∘∙ u} {b = const∙ _ _}) eq)

        difference : (u w : S₊∙ 11 →∙ B) → Path (S₊ 11 → typ Q) (P.inr ∘ fst w) (P.inr ∘ fst u) →
          Reaches (Sphere.value 10 (fst ∘ fst u) G.· G.inv (Sphere.value 10 (fst ∘ fst w)))
        difference u w p = subst Reaches
          (pres· (snd read) ST.∣ u ∣₂ (H.inv ST.∣ w ∣₂) ∙ cong₂ G._·_ (sym (natural u))
            (presinv (snd read) ST.∣ w ∣₂ ∙ cong G.inv (sym (natural w))))
          (through (ST.∣ u ∣₂ H.· H.inv ST.∣ w ∣₂)
            (pres· (snd q) ST.∣ u ∣₂ (H.inv ST.∣ w ∣₂) ∙ cong (fst q ST.∣ u ∣₂ K.·_)
              (presinv (snd q) ST.∣ w ∣₂ ∙ cong K.inv (pointed {Y = typ Q , P.inr r} (isConnectedSubtr 3 9 c)
                 (proj ∘∙ w) (proj ∘∙ u) p)) ∙ K.·InvR _))

    cr : isConnected 2 R
    cr = isConnectedFun→isConnected 2 (isConnectedFunCancel i (λ _ → tt) 1
      (isConnectedFunSubtr 1 10 i ci) (isConnected→isConnectedFun 2 (isConnectedSubtr 2 2 cx)))

    abstract
      inverse : (y : S₊ 11 → L) → G.inv (Sphere.value 10 (sym ∘ y)) ≡ Sphere.value 10 y
      inverse y = sym (G.·IdR _) ∙ cong (G.inv b G.·_) (sym z)
        ∙ G.·Assoc _ _ _ ∙ cong (G._· x) (G.·InvL b) ∙ G.·IdL x
        where
        b x : fst A
        b = Sphere.value 10 (sym ∘ y)
        x = Sphere.value 10 y
        z : b G.· x ≡ G.1g
        z = sym (plus 10 (sym ∘ y) y) ∙ cong (Sphere.value 10) (funExt λ t → lCancel (y t))
          ∙ scale 10 0 y

      twice : (y : S₊ 11 → L) → Reaches (pos 2 ℤ[ A ]· Sphere.value 10 y)
      twice y = T.rec T.squash₁ (λ { (u , w , a , b , p) →
        Tr.rec T.squash₁ (λ e → subst Reaches
          (cong₂ G._·_ (cong (Sphere.value 10) a)
            (cong G.inv (cong (Sphere.value 10) b) ∙ inverse y ∙ sym (G.·IdR _)))
          (At.difference (u north) (u , refl) (w , e) p))
        (fst (isConnectedPath 1 cr (w north) (u north))) }) (S.reflect y)

  abstract
    compress : (x : fst A) → Reaches (pos 2 ℤ[ A ]· x)
    compress = ST.elim (λ _ → isProp→isSet T.squash₁) λ f →
      let j = botᵣIso {A = S₊∙ 2} 11 in
      subst (λ z → Reaches (pos 2 ℤ[ A ]· z))
        (Read.pointed 10 (Iso.inv j f) ∙ cong ST.∣_∣₂ (Iso.sec j f))
        (twice (fst (Iso.inv j f)))
