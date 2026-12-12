{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.BinaryPeriod where

open import Cubical.Foundations.Prelude
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import StemSeven.CircleExponents using (Exponent)

private
  module ConePeriod where
    -- In degree nine the cone exact sequence has outer terms given by
    -- the cokernel in degree nine and the kernel in degree eight.
    -- When the former vanishes, an exponent of the latter suffices.
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit)
    open import Cubical.Foundations.Equiv using (idEquiv; invEq; retEq)
    open import Cubical.Data.Nat using (ℕ; _+_; suc)
    open import Cubical.Data.Nat.Order using (_≤_)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Sigma using (ΣPathP)
    open import Cubical.HITs.Sn using (S₊∙)
    open import Cubical.Homotopy.Group.Base
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
    import StemSeven.MooreCone as Cone

    module On (r : ℕ) (f : S₊∙ (suc r) →∙ S₊∙ (suc r)) where
      open Cone.On r (fst f)
      A = S₊∙ n
      private
        open IsGroupHom
        adjust : X ≃∙ A
        adjust = idEquiv _ , snd f

        module At (m : ℕ) where
          iso = π'Iso m adjust
          down = Q.fib→A m
          entry = π'∘∙Hom m rim
          project = π'∘∙Hom m f
          rebase = GroupEquiv→GroupHom iso
          forward = fst rebase

          abstract
            compare : (x : π' (suc m) A) → fst project x ≡ forward (fst down (fst entry x))
            compare = ST.elim (λ _ → ST.isSetPathImplicit) λ a → cong ST.∣_∣₂
              (cong (_∘∙ a) e ∙ ∘∙-assoc adj ((fst , refl) ∘∙ rim) a
                ∙ cong (adj ∘∙_) (∘∙-assoc (fst , refl) rim a))
              where
              adj : X →∙ A
              adj = fst (fst adjust) , snd adjust
              e : f ≡ adj ∘∙ ((fst , refl) ∘∙ rim)
              e = ΣPathP (refl , lUnit (snd f) ∙ cong (_∙ snd f) (rUnit refl))

        module U = At 7
        module V = At 8

        abstract
          vanish : isSurjective V.project → (x : π' 9 X) → isInKer push x
          vanish onto x = T.rec (ST.squash₂ _ _) (λ { (y , p) →
            Q.Im-fib→A⊂Ker-A→B 8 x T.∣ fst V.entry y ,
              sym (retEq (fst V.iso) _) ∙ cong (invEq (fst V.iso)) (sym (V.compare y) ∙ p)
              ∙ retEq (fst V.iso) x ∣₁ })
            (onto (V.forward x))

      abstract
        period : 9 ≤ n + r → isSurjective (π'∘∙Hom 8 f) →
          (k : ℕ) → ((x : π' 8 A) → isInKer (π'∘∙Hom 7 f) x →
            pos k ℤ[ π'Gr 7 A ]· x ≡ 1π' 8) → Exponent k (π'Gr 8 Y)
        period c onto k kill x = T.rec (ST.squash₂ _ _) (λ { (z , e) →
          sym e ∙ vanish onto z }) (exact _ (homPresℤ· ∂ x (pos k) ∙ zero))
          where
          zero : pos k ℤ[ π'Gr 7 Q.fib ]· fst ∂ x ≡ 1π' 8
          zero = T.rec (ST.squash₂ _ _) (λ { (a , p) →
            cong (pos k ℤ[ π'Gr 7 Q.fib ]·_) (sym p) ∙ sym (homPresℤ· R a (pos k))
              ∙ cong (fst R) (kill a (U.compare a ∙ cong U.forward
                (cong (fst U.down) p ∙ Q.Im-B→fib⊂Ker-fib→A 7 _ T.∣ x , refl ∣₁)
                ∙ pres1 (snd U.rebase))) ∙ pres1 (snd R) })
            (cover c (fst ∂ x))

private
  module MooreThreePeriod where
    -- The absolute degree-three attachment eliminates the bottom
    -- π₉(S⁵) term completely. The key input is James's surjectivity
    -- one dimension above the Freudenthal range.
    open import Cubical.Foundations.Pointed
    open import Cubical.Data.Int using (ℤ; pos; negsuc; abs; abs→⊎)
    open import Cubical.Data.Sum.Base using (inl; inr)
    open import Cubical.HITs.Sn using (S₊∙)
    open import Cubical.Homotopy.Group.Base
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import Cubical.Algebra.Group.Morphisms using (isSurjective)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·-negsuc)
    open import StemSeven.JamesFourth using (E₄; first-onto)
    open import StemSeven.EtaPre using (module With)
    open import StemSeven.ThirdMap using (D; G; unit; Degree; scale)

    private
      A = π'Gr 8 (S₊∙ 5)
      module H = GroupStr (snd A)

      positive : (B : Group₀) (v : fst B) (k : ℤ) →
        k ℤ[ B ]· v ≡ GroupStr.1g (snd B) → pos (abs k) ℤ[ B ]· v ≡ GroupStr.1g (snd B)
      positive B v (pos n) p = p
      positive B v (negsuc n) p = sym (GroupTheory.invInv B _)
        ∙ cong (GroupStr.inv (snd B)) (sym (ℤ·-negsuc B n v) ∙ p) ∙ GroupTheory.inv1g B

      module For (f : S₊∙ 5 →∙ S₊∙ 5) (k : ℤ) (p : ST.∣ f ∣₂ ≡ k ℤ[ D ]· unit) where
        h = π'∘∙Hom 8 f
        abstract
          on-susp : (b : π' 8 (S₊∙ 4)) → fst h (fst E₄ b) ≡ k ℤ[ A ]· fst E₄ b
          on-susp = ST.elim (λ _ → ST.isSetPathImplicit) λ a →
            let by = With.At.by a (S₊∙ 5) in
            cong (fst by) p ∙ homPresℤ· by unit k
              ∙ cong (k ℤ[ A ]·_) (cong ST.∣_∣₂ (∘∙-idʳ (suspMap 7 a)))

          all-nine : (x : fst A) → fst h x ≡ k ℤ[ A ]· x
          all-nine x = T.rec (ST.squash₂ _ _) (λ { (b , e) →
            cong (fst h) (sym e) ∙ on-susp b ∙ cong (k ℤ[ A ]·_) e }) (first-onto x)

        module WithTwo (e : Exponent 2 A) where
          three : (x : fst A) → pos 3 ℤ[ A ]· x ≡ x
          three x = cong (x H.·_) (e x) ∙ H.·IdR x

          abstract
            onto : abs k ≡ 3 → isSurjective h
            onto a x with abs→⊎ k 3 a
            ... | inl q = T.∣ x , all-nine x ∙ cong (_ℤ[ A ]· x) q ∙ three x ∣₁
            ... | inr q = T.∣ H.inv x , all-nine (H.inv x) ∙ cong (_ℤ[ A ]· H.inv x) q
              ∙ ℤ·-negsuc A 2 (H.inv x) ∙ cong H.inv (three (H.inv x))
              ∙ GroupTheory.invInv A x ∣₁

    abstract
      period : Exponent 2 (π'Gr 8 (S₊∙ 5)) → (f : S₊∙ 5 →∙ S₊∙ 5) →
        Degree f → Exponent 3 (π'Gr 8 (P.cofib∙ (fst f)))
      period e f (k , a , p) = ConePeriod.On.period 4 f (0 , refl) (For.WithTwo.onto f k p e a)
        3 (λ x q → cong (λ d → pos d ℤ[ G ]· x) (sym a)
        ∙ positive G x k (sym (scale f k p x) ∙ q))

private
  module EightPeriod where
    -- Collapse X₄ after multiplying the readout by four. The remaining
    -- two pairs of cells contribute their exponents independently.
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Univalence using (ua)
    open import Cubical.Foundations.Equiv using (compEquiv)
    open import Cubical.Foundations.Isomorphism using (isoToEquiv)
    open import Cubical.Data.Nat using (ℕ; suc; _·_)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import StemSeven.FromThree using (S)
    open import StemSeven.CellChain using (Chain; module On)
    open import StemSeven.ChainEight using (module For)
    open import StemSeven.MooreJamesCell using (R)
    open import StemSeven.MooreBottom using (module Pair)
    open import StemSeven.PairCollapse using (pair; inc)
    open import StemSeven.PairQuotient using (module Q)
    open import StemSeven.ProjectiveExtension using (L; power; module Sphere)
    open import StemSeven.SphereAction using (module Read; scale)
    import StemSeven.PeriodCarry as Carry

    private
      cone : (n : ℕ) (f : S₊ (suc n) → S₊ (suc n)) → isConnected (suc (suc n)) (P.cofib f)
      cone n f = isConnectedCofib n (isConnectedFunCancel' f (λ _ → tt) (suc n)
        (isConnected→isConnectedFun _ (sphereConnected (suc n)))
        (isConnected→isConnectedFun _ (isConnectedSubtr (suc n) 1 (sphereConnected (suc n)))))

      abstract
        kill : (A : Type₀) (f : A → L) (k : ℕ) → Carry.Everywhere k A →
          (y : S₊ 9 → A) → pos k ℤ[ S ]· Sphere.value 8 (f ∘ y) ≡ 1π' 10
        kill A f k p y = cong (pos k ℤ[ S ]·_) (U.natural (y , refl))
          ∙ sym (homPresℤ· U.read ST.∣ y , refl ∣₂ (pos k))
          ∙ cong (fst U.read) (p (y (ptSn 9)) ST.∣ y , refl ∣₂)
          ∙ IsGroupHom.pres1 (snd U.read)
          where module U = Read.Along 8 (A , y (ptSn 9)) f

    module Along (t : Chain R) where
      open On t
      open For t
      open Q a₄ a₅ a₆ a₇ a₈ a₉ public using (u; v; Y6; Y8)
      open Q a₄ a₅ a₆ a₇ a₈ a₉ using (i; ci; q6; q8)

      private
        g = inc a₇ ∘ inc a₆
        first = pair a₄ a₅
        next = compEquiv (isoToEquiv (P.PushoutDistr.PushoutDistrIso (λ _ → tt) q6 g)) (pair a₆ a₇)
        paste : (f : typ Y6 → L) → ((x : P.cofib a₅) → f (q6 x) ≡ power 4 (read₈ (g x))) →
          typ Y8 → L
        paste f e (P.inl x) = f x
        paste f e (P.inr x) = power 4 (read₈ x)
        paste f e (P.push x j) = e x j

        abstract
          conn : isConnected 6 (typ Y6)
          conn = subst (isConnected 6) (sym (ua first)) (cone 4 u)
          descend : T.∥ Σ[ r ∈ (typ Y8 → L) ] ((x : X₈) → r (q8 x) ≡ power 4 (read₈ x)) ∥₁
          descend = T.map (λ { (r , e) → paste r e , λ _ → refl })
            (Pair.factor a₃ (inc a₅ ∘ inc a₄) (read₈ ∘ g))

      abstract
        quotient : (k : ℕ) → Exponent 3 (π'Gr 8 (P.cofib∙ u)) → Exponent k (π'Gr 8 (P.cofib∙ v)) →
          Carry.Everywhere (3 · k) (typ Y8)
        quotient k low high b = Carry.On.At.carry i conn ci b 3
          (Carry.transport-period 3 first (isConnectedSubtr 2 4 (cone 4 u)) (P.inl tt) low) k
          (Carry.transport-period k next (isConnectedSubtr 2 6 (cone 6 v)) (P.inl tt) high (P.inl tt))

        eight : (d : ℕ) → Carry.Everywhere d (typ Y8) →
          (x : fst S) → Reaches x → pos (d · 4) ℤ[ S ]· x ≡ 1π' 10
        eight d e x p = multiply S x d 4 ∙ T.rec (ST.squash₂ _ _) (λ { (r , q) →
          T.rec (ST.squash₂ _ _) (λ { (y , h) → cong (pos d ℤ[ S ]·_) (sym
            (cong (Sphere.value 8) (funExt (q ∘ y)) ∙ scale 8 4 (read₈ ∘ y) ∙ cong (pos 4 ℤ[ S ]·_) h))
            ∙ kill (typ Y8) r d e (q8 ∘ y) }) p }) descend

        period : (d : ℕ) → Carry.Everywhere d (typ Y8) →
          ((x : fst S) → Reaches (pos 5 ℤ[ S ]· x)) → Exponent ((d · 4) · 5) S
        period d e rep x = multiply S x (d · 4) 5 ∙ eight d e _ (rep x)

-- Excision through X₈/X₄ gives exponent six. The lower two cells
-- cost a factor of four, and the final two cells a factor of five.
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import StemSeven.FromThree using (S)
open import StemSeven.EnhancedChain using (Enhanced; stages)
open import StemSeven.PeriodCarry using (Everywhere)
import StemSeven.MiddleDegree as Deg

import StemSeven.MooreFourPeriod as Four

import StemSeven.JamesEight as James

NineFive : Type₀
NineFive = Exponent 2 (π'Gr 8 (S₊∙ 5))

module Using (e : Enhanced) where
  open Enhanced e
  open EightPeriod.Along t
  private
    module D = Deg.On t r₆ e₆ r₈ e₈
  abstract
    six : NineFive → Exponent 3 (π'Gr 8 (P.cofib∙ u))
    six low x = T.rec (ST.squash₂ _ _) (λ { (p , q) → MooreThreePeriod.period low (u , p) q x }) D.degree₃

    upper : Exponent 2 (π'Gr 8 (P.cofib∙ v))
    upper x = T.rec (ST.squash₂ _ _) (λ { (p , q) → Four.period (v , p) q x }) D.degree₄

    relative : NineFive → Everywhere 6 (typ Y8)
    relative low = quotient 2 (six low) upper

    total : NineFive → Exponent 120 S
    total low = period 6 (relative low) (James.For.times-five t)

abstract
  bound : NineFive → Exponent 120 S
  bound low x = T.rec (ST.squash₂ _ _) (λ e → Using.total e low x) stages
