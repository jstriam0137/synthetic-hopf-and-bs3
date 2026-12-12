{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.TripleBoundary where

-- After composition with η₇ the measure has exponent two. It suffices
-- to classify triples in the third stem, since tripling then has no effect.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int using (ℤ; pos; negsuc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat using (ℕ; suc; zero)
open import Cubical.Data.Nat.Mod using (<→mod≡id)
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Functions.Surjection using (isSurjection)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ→Fin; isHomℤ→Fin)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·; rUnitℤ·ℤ; ℤ·-negsuc)
open import StemSeven.JamesEta using (η₆; η₇; module W₄; wη)
import StemSeven.JamesEta as Eta
open import StemSeven.JamesFibre using (Map; Chart)
import StemSeven.JamesCoordinates as C
import StemSeven.JamesCorrection as D
import StemSeven.JamesSuspension as S
import StemSeven.TripleNormal as Normal
import StemSeven.JamesResidual as R
open import StemThree.FiniteFamilyBound using (Bound)

open import StemSeven.JamesThirdStem using (EtaOnto)
open import StemSeven.TripleTop using (Triples)

private
  module Powers (A : Group₀) (x : fst A) where
    module V = GroupStr (snd A)
    open V
    Read : fst A → Type₀
    Read y = (y ≡ 1g) ⊎ (y ≡ x)

    module _ (two : x · x ≡ 1g) where
      plus : (m : ℕ) → Read (pos m ℤ[ A ]· x)
      plus zero = inl refl
      plus (suc m) with plus m
      ... | inl p = inr (cong (x ·_) p ∙ ·IdR x)
      ... | inr p = inl (cong (x ·_) p ∙ two)

      minus : (y : fst A) → Read y → Read (inv y)
      minus y (inl p) = inl (cong inv p ∙ GroupTheory.inv1g A)
      minus y (inr p) = inr (cong inv p ∙ sym (·IdR (inv x))
        ∙ cong (inv x ·_) (sym two) ∙ ·Assoc _ _ _ ∙ cong (_· x) (·InvL x) ∙ ·IdL _)

      classify : (k : ℤ) → Read (k ℤ[ A ]· x)
      classify (pos m) = plus m
      classify (negsuc m) = subst Read (sym (ℤ·-negsuc A m x)) (minus _ (plus (suc m)))

  open IsGroupHom
  module U = GroupStr (snd W₄.G)
  module V = GroupStr (snd W₄.GΣ)

module On (q : Map) (s : Chart q) (cover : Triples (pos 3 ℤ[ W₄.GΣ ]· fst W₄.E ST.∣ q ∣₂)) where
  module Tests = Eta.On q
  module B = C.On q s 6 using (D; ∂; module Q; representative; E)
  private
    Q : fst W₄.G
    Q = ST.∣ q ∣₂
    measure = compGroupHom S.byEta B.∂
    module M = GroupStr (snd B.D)
    module P = Powers B.D (fst measure W₄.square)
    abstract
      involution : (z : fst W₄.G) → fst measure z M.· fst measure z ≡ M.1g
      involution = ST.elim (λ _ → isProp→isSet (M.is-set _ _)) λ f →
        sym (pres· (snd B.∂) (fst S.byEta ST.∣ f ∣₂) (fst S.byEta ST.∣ f ∣₂))
        ∙ cong (fst B.∂) (D.product-order f) ∙ pres1 (snd B.∂)

      same-triple : (z : fst W₄.G) → fst measure (pos 3 ℤ[ W₄.G ]· z) ≡ fst measure z
      same-triple z = homPresℤ· measure z (pos 3)
        ∙ cong (fst measure z M.·_) (cong (fst measure z M.·_) (M.·IdR _) ∙ involution z)
        ∙ M.·IdR _
      trivial : (k : ℤ) → isInKer measure (k ℤ[ W₄.G ]· Q)
      trivial k = homPresℤ· measure Q k ∙ cong (k ℤ[ B.D ]·_)
        (cong (fst B.∂) (S.on-map q) ∙ B.Q.Im-A→B⊂Ker-B→fib 6
          ST.∣ q ∘∙ η₇ ∣₂ PT.∣ ST.∣ η₇ ∣₂ , refl ∣₁)
        ∙ rUnitℤ· B.D k

      order : fst measure W₄.square M.· fst measure W₄.square ≡ M.1g
      order = sym (pres· (snd B.∂) (fst S.byEta W₄.square) (fst S.byEta W₄.square)) ∙ cong (fst B.∂) (D.product-order W₄.w)
        ∙ pres1 (snd B.∂)

    module N = Normal.At W₄.G W₄.GΣ W₄.E Q W₄.square W₄.kernel→multiple cover

    abstract
      read : (z : fst W₄.G) → PT.∥ P.Read (fst measure z) ∥₁
      read z = PT.map step (N.decompose z)
        where
        step : N.Decomposition z → P.Read (fst measure z)
        step (k , m , p) = subst P.Read (sym (homPresℤ· measure W₄.square k)
          ∙ sym (M.·IdR _) ∙ cong (fst measure a M.·_) (sym (trivial m))
          ∙ sym (pres· (snd measure) a b) ∙ cong (fst measure) p ∙ same-triple z)
          (P.classify order k)
          where
          a b : fst W₄.G
          a = k ℤ[ W₄.G ]· W₄.square
          b = m ℤ[ W₄.G ]· Q

  abstract
    boundary : EtaOnto → Tests.BoundaryTest
    boundary onto x = PT.rec PT.squash₁ use (onto (fst (B.representative x)))
      where
      use : (Σ[ u ∈ π' 6 (S₊∙ 3) ] D.precompose u ≡ fst (B.representative x)) →
        PT.∥ isInKer B.∂ x ⊎ (fst B.∂ x ≡ fst B.∂ wη) ∥₁
      use (u , p) = PT.map
        (λ { (inl r) → inl (track ∙ r)
           ; (inr r) → inr (track ∙ r ∙ cong (fst B.∂) (S.on-map W₄.w)) })
        (read (fst S.first u))
        where
        track : fst B.∂ x ≡ fst measure (fst S.first u)
        track = sym (cong (fst B.∂) (D.suspend-product u ∙ cong (fst B.E) p)
          ∙ snd (B.representative x))

    fourth-stem : EtaOnto → isContr (π' 11 (S₊∙ 7))
    fourth-stem onto = D.On.fourth-stem q s (boundary onto)

