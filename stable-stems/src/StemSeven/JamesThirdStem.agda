{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.JamesThirdStem where

-- Use precisely the signature of GeneratorClient.check-equiv/check-one.
-- It is not necessary to rebuild the quaternionic construction here.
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
import StemSeven.JamesResidual as R
open import StemThree.FiniteFamilyBound using (Bound)

EtaOnto : Type₀
EtaOnto = isSurjection D.precompose

Third = GroupEquiv (ℤGroup/ 24) (π'Gr 7 (S₊∙ 5))

AtOne : Map → Third → Type₀
AtOne q e = fst (fst e) (1 , tt) ≡ ST.∣ suspMap 6 q ∣₂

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

  quotient : GroupHom ℤGroup (ℤGroup/ 24)
  quotient = ℤ→Fin 23 , isHomℤ→Fin 23

  residue : (a : Fin 24) → fst quotient (pos (fst a)) ≡ a
  residue (n , p) = toℕ-injective {k = 24} (<→mod≡id n 24 (<ᵗ→< {n} {24} p))

  open IsGroupHom
  module U = GroupStr (snd W₄.G)
  module V = GroupStr (snd W₄.GΣ)

module On (q : Map) (s : Chart q) (e : Third) (one : AtOne q e) where
  module Tests = Eta.On q
  module B = C.On q s 6
  private
    Q : fst W₄.G
    Q = ST.∣ q ∣₂
    measure = compGroupHom S.byEta B.∂
    module M = GroupStr (snd B.D)
    module P = Powers B.D (fst measure W₄.square)
    eq = compGroupHom quotient (GroupEquiv→GroupHom e)
    degree : fst W₄.GΣ → ℤ
    degree y = pos (fst (invEq (fst e) y))

    abstract
      covers : (y : fst W₄.GΣ) → fst W₄.E (degree y ℤ[ W₄.G ]· Q) ≡ y
      covers y = homPresℤ· W₄.E Q (degree y) ∙ cong (degree y ℤ[ W₄.GΣ ]·_) (sym one)
        ∙ sym (homPresℤ· eq (pos 1) (degree y)) ∙ cong (fst eq) (rUnitℤ·ℤ (degree y))
        ∙ cong (fst (fst e)) (residue (invEq (fst e) y)) ∙ secEq (fst e) y

      trivial : (k : ℤ) → isInKer measure (k ℤ[ W₄.G ]· Q)
      trivial k = homPresℤ· measure Q k ∙ cong (k ℤ[ B.D ]·_)
        (cong (fst B.∂) (S.on-map q) ∙ B.Q.Im-A→B⊂Ker-B→fib 6
          ST.∣ q ∘∙ η₇ ∣₂ PT.∣ ST.∣ η₇ ∣₂ , refl ∣₁)
        ∙ rUnitℤ· B.D k

      order : fst measure W₄.square M.· fst measure W₄.square ≡ M.1g
      order = sym (pres· (snd B.∂) (fst S.byEta W₄.square) (fst S.byEta W₄.square)) ∙ cong (fst B.∂) (D.product-order W₄.w)
        ∙ pres1 (snd B.∂)

      read : (z : fst W₄.G) → PT.∥ P.Read (fst measure z) ∥₁
      read z = PT.map (λ { (k , p) → subst P.Read
        (sym (homPresℤ· measure W₄.square k) ∙ cong (fst measure) p ∙ same)
        (P.classify order k) }) (W₄.kernel→multiple diff null)
        where
        d : ℤ
        d = degree (fst W₄.E z)
        diff : fst W₄.G
        diff = z U.· U.inv (d ℤ[ W₄.G ]· Q)
        null : isInKer W₄.E diff
        null = pres· (snd W₄.E) _ _ ∙ cong (fst W₄.E z V.·_)
          (presinv (snd W₄.E) _ ∙ cong V.inv (covers _)) ∙ V.·InvR _
        same : fst measure diff ≡ fst measure z
        same = pres· (snd measure) _ _ ∙ cong (fst measure z M.·_)
          (presinv (snd measure) _ ∙ cong M.inv (trivial d) ∙ GroupTheory.inv1g B.D) ∙ M.·IdR _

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

    bound : R.TwoCosets → Bound 15 (π' 10 (S₊∙ 3))
      → EtaOnto → Bound 120 (π' 14 (S₊∙ 7))
    bound two lower onto = D.On.bound q s two lower (boundary onto)
