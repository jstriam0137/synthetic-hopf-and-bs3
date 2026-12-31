{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CircleReadback where

-- A connected model of the total space over ΩS³ gives actual
-- coordinates above degree three, at any chosen basepoint.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Path using (compPathrEquiv)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.HLevels using (isOfHLevel; isOfHLevelPlus)
open import Cubical.Foundations.Isomorphism using (iso; isoToIsEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc; +-zero; +-comm)
open import Cubical.HITs.Sn using (S₊; S₊∙)
import Cubical.Data.Sigma
import Cubical.Foundations.GroupoidLaws
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import HopfKernel.AttachmentKernel using (post-surjective; post-injective)
open import TorusSmallRestriction using (BT)
open import StemSeven.ProjectiveExtension using (L; module Sphere)
open import StemSeven.SphereAction using (module Read)
open import SevenFibreHopf using (module Adj)
open import StemSeven.MooreJamesCell using (R; b)

private
  abstract
    zero : (k : ℕ) → isContr (π' (4 + k) BT)
    zero k = Cubical.Foundations.HLevels.isOfHLevelRetractFromIso 0 (fst (π'Gr≅πGr (3 + k) BT))
      (S.isContr→isContrSetTrunc (hLevΩ+ {A = BT} 0 (4 + k)
        (subst (λ j → isOfHLevel j (typ BT)) (+-comm k 4 ∙ sym (+-zero (4 + k)))
          (isOfHLevelPlus k (Tr.isOfHLevelTrunc 4)))))

module On (k : ℕ) (X : Pointed₀) (i : typ X → R) (c : isConnectedFun (4 + k + 2) i) where
  private
    n = 3 + k
    A : Pointed₀
    A = L , fst (i (pt X))
    f : A →∙ BT
    f = b , sym (snd (i (pt X)))
    module Q = π'LES f
    w : R → typ Q.fib
    w (x , q) = x , sym q
    g : X →∙ Q.fib
    g = (λ x → w (i x)) , refl

    abstract
      connected : isConnectedFun (4 + k + 2) (fst g)
      connected = isConnectedComp w i _ (isEquiv→isConnected w
        (isoToIsEquiv (iso w (λ z → fst z , sym (snd z)) (λ _ → refl) (λ _ → refl))) _) c

      compare : GroupEquiv (π'Gr n X) (π'Gr n Q.fib)
      compare = BijectionIsoToGroupEquiv (bijIso (π'∘∙Hom n g) (post-injective n g connected)
        (post-surjective n g (isConnectedFun≤ _ _ _ (1 , sym (+-suc (4 + k) 1)) connected)))

      forget : GroupEquiv (π'Gr n Q.fib) (π'Gr n A)
      forget = BijectionIsoToGroupEquiv (bijIso (Q.fib→A n) inject
        (λ x → Q.Ker-A→B⊂Im-fib→A n x (isContr→isProp (zero k) _ _)))
        where
        inject : isInjective (Q.fib→A n)
        inject x z = T.rec (S.squash₂ _ _) (λ { (v , t) → sym t
          ∙ cong (fst (Q.B→fib n)) (isContr→isProp (zero (suc k)) v _)
          ∙ IsGroupHom.pres1 (snd (Q.B→fib n)) }) (Q.Ker-fib→A⊂Im-B→fib n x z)

      projects : (u : S₊∙ (4 + k) →∙ X) →
        fst (fst forget) (fst (fst compare) S.∣ u ∣₂) ≡ S.∣ (fst ∘ i , refl) ∘∙ u ∣₂
      projects u = cong S.∣_∣₂ (sym (∘∙-assoc (fst , refl) g u) ∙
        cong (_∘∙ u) (Cubical.Data.Sigma.ΣPathP (refl , sym (Cubical.Foundations.GroupoidLaws.rUnit refl))))

    normalized : A ≃∙ Ω (S₊∙ 3)
    normalized = compPathrEquiv (sym (pt A)) , Cubical.Foundations.GroupoidLaws.rCancel (pt A)
    all = compGroupEquiv (compGroupEquiv compare forget)
      (compGroupEquiv (π'Iso n normalized) (GroupIso→GroupEquiv (Adj.adj (S₊∙ 2) n)))

  abstract
    equivalence : GroupEquiv (π'Gr (3 + k) X) (π'Gr (4 + k) (S₊∙ 3))
    equivalence = all

    natural : (u : S₊∙ (4 + k) →∙ X) →
      Sphere.value (3 + k) (fst ∘ i ∘ fst u) ≡ fst (fst equivalence) S.∣ u ∣₂
    natural u = Read.Along.natural n X (fst ∘ i) u ∙ cong (fst (Adj.up (S₊∙ 2) n))
      (cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl)
        ∙ cong (fst (fst (π'Iso n normalized))) (sym (projects u)))
