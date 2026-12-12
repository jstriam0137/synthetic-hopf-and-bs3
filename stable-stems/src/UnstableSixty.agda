{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module UnstableSixty where

-- If suspension out of π₁₃(S⁶) is injective, its image is the
-- subgroup of doubles in π₁₄(S⁷). The same hypothesis eliminates
-- the binary kernel of the sixfold suspension of π₁₀(S³).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc; _·_; snotz)
open import Cubical.Data.Nat.Mod using (<→mod≡id)
open import Cubical.Data.Nat.Order using (<-·ʳ)
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.FiniteFamilyBound using (Bound; ImageBound)
open import StemSeven.Residues using (reduce)
open import StemSeven.Projection using (Projection; SphereFibre)
open import StemSeven.PrimaryAssembly using (E; three; three-injective; first-equivalence; module Low)
import StemSeven.JamesBound as B
import StemSeven.JamesDescent as J
import StemSeven.Parity as P
import StemSeven.Divisibility as D
import StemSeven.Cyclic240 as Cyclic
import UnstableTen

-- The same argument applies one degree earlier. For m ≥ 2 the
-- nonzero doubles 2, 4, …, 2(m − 1) have not yet wrapped modulo 2m.
module Halve (k : ℕ) {A H : Group₀} (u : GroupHom A H)
    (inj : isInjective u) (small : ImageBound (suc (suc k)) (fst u))
    (chart : GroupEquiv (ℤGroup/ (suc (suc k) · 2)) H)
    (cover : (y : fst H) → isInIm u (pos 2 ℤ[ H ]· y)) where
  private
    module A = GroupStr (snd A)
    m = suc (suc k)
    d = m · 2
    j = suc (suc k · 2)
    forward = GroupEquiv→GroupHom chart
    target = pos 2 ℤ[ H ]· fst forward (1 , tt)
    preimage : Type₀
    preimage = Σ[ x ∈ fst A ] fst u x ≡ target

    abstract
      unique : isProp preimage
      unique a b = Σ≡Prop (λ _ → GroupStr.is-set (snd H) _ _)
        (isInjective→isMono u inj (snd a ∙ sym (snd b)))

      lift-two : preimage
      lift-two = T.rec unique (λ v → v) (cover (fst forward (1 , tt)))

      bound : Bound m (fst A)
      bound n f = T.map (λ { (lab , p) → lab , λ i j r →
        isInjective→isMono u inj (p i j r) }) (small n f)

    x = fst lift-two
    coordinate = compGroupHom u (GroupEquiv→GroupHom (invGroupEquiv chart))
    module Check = D.On A x

    abstract
      two : pos 2 ℤ[ ℤGroup/ d ]· (1 , tt) ≡ (2 , tt)
      two = toℕ-injective {k = d}
        (reduce j (1 , tt) 2 ∙ <→mod≡id 2 d (<ᵗ→< {n = 2} {m = d} tt))

      read : fst coordinate x ≡ (2 , tt)
      read = cong (invEq (fst chart)) (snd lift-two
        ∙ sym (homPresℤ· forward (1 , tt) (pos 2))) ∙ retEq (fst chart) _ ∙ two

      survives : Check.Apart (suc k)
      survives i h = let n = suc (fst i) in
        snotz (sym (<→mod≡id (n · 2) d (<-·ʳ {k = 1} (<ᵗ→< {n = n} {m = m} (snd i))))
          ∙ sym (reduce j (2 , tt) n)
          ∙ cong fst (cong (pos n ℤ[ ℤGroup/ d ]·_) (sym read)
            ∙ sym (homPresℤ· coordinate x (pos n))
            ∙ cong (fst coordinate) h ∙ IsGroupHom.pres1 (snd coordinate)))

      distinct : {i j : Fin m} → Check.multiple (fst i) ≡ Check.multiple (fst j) → i ≡ j
      distinct {i} {j} p = toℕ-injective {k = m} (Check.distinct (suc k) survives i j p)

    module C = Cyclic.Distinct.From A x (suc k) bound distinct

  abstract
    equivalence : GroupEquiv (ℤGroup/ m) A
    equivalence = C.equivalence

    suspension-one : fst u (fst (fst equivalence) (1 , tt)) ≡ target
    suspension-one = cong (fst u) (A.·IdR x) ∙ snd lift-two

module Doubles = Halve 58

thirteen-six : isInjective B.Six.suspension → ImageBound 60 (fst B.Six.suspension) →
  GroupEquiv (ℤGroup/ 120) (π'Gr 13 (S₊∙ 7)) → GroupEquiv (ℤGroup/ 60) (π'Gr 12 (S₊∙ 6))
thirteen-six inj small chart = Doubles.equivalence B.Six.suspension inj small chart J.ToSeven.twice

module Given (h : Projection) (s : SphereFibre h) (inj : isInjective B.Six.suspension) where
  private module U = UnstableTen.Given h s

  abstract
    six-injective : isInjective E
    six-injective x p = three-injective x (inj (fst three x) (P.On.mono h s _ p))

    trivial : isContr (fst U.Binary)
    trivial = isInjective→isContrKer (Low.scale 2)
      (λ x p → six-injective x (U.two-in-kernel x p))

    ten-three : GroupEquiv (ℤGroup/ 15) (π'Gr 9 (S₊∙ 3))
    ten-three = U.if-trivial trivial

    eleven-four : GroupEquiv (ℤGroup/ 15) (π'Gr 10 (S₊∙ 4))
    eleven-four = compGroupEquiv ten-three first-equivalence
