{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimWhitehead where

-- The image of the Whitehead square in the quaternionic coordinate
-- is multiplication by ±2 on suspended arguments. Every double
-- in π₁₄(S⁷) is such an argument.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_; _∘∙_; idfun∙; ∘∙-idˡ)
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Nat.Base using (ℕ) renaming (_·_ to _*_)
open import Cubical.Data.Int using (ℤ; pos; abs; abs→⊎; abs·)
import Cubical.Data.Nat as Nat
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Homotopy.HopfInvariant.Homomorphism using (GroupHom-HopfInvariant-π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; invGroupEquiv; makeIsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·-negsuc; ℤ·≡·; rUnitℤ·)
open import HopfKernel.Brunerie using (module Quaternionic)
open import HopfKernel.WhiteheadSquare using (module Four)
open import StemSeven.FourthStem using (q; chart)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.FiniteFamilyBound using (ImageBound; isPropImageBound; precompose-surjection; image-via)
open import HopfLiftDesuspension using (suspend-composite-at)
open import CyclicKernel using (module Relation)
open import UnstableClient using (fourteen-seven)
import UnstableQuaternion as Split
import StemSeven.JamesSuspension as S
import StemSeven.JamesDescent as J
import StemSeven.EtaPre as Pre
open import QuaternionicImage using (B; D; G; E₃)
import OddFourthReduction
open OddFourthReduction.Coordinates using (module A; top; e; tail; module U; module Y)
open import Cubical.Foundations.Pointed using (∘∙-idʳ)
open import Cubical.Foundations.GroupoidLaws using (cong-∙∙; rUnit; lUnit)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.HITs.Wedge using (fold⋁)
open import Cubical.HITs.Sn using (σS; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (sphere→Join)
open import Cubical.HITs.Join using (join; inl; inr; push)
open import Cubical.Homotopy.Whitehead using ([_∣_]-pre)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import SuspendedClasses using (pointed)
open import RimSphere using (module M)

post = π'∘∙Hom 13 Quaternionic.w

private
  open IsGroupHom
  module W = Quaternionic
  module P = Split.Given q chart 5
  module V = GroupStr (snd W.GΣ)
  module L = GroupStr (snd (π'Gr 5 (S₊∙ 3)))
  H = GroupHom-HopfInvariant-π' 2
  Q = ∣ q ∣₂
  E² = compGroupHom S.first W.E

  -- Compute only the absolute value of the top coefficient of w₄.
  abstract
    coordinates : Σ[ n ∈ ℤ ] Σ[ d ∈ π' 6 (S₊∙ 3) ]
      GroupStr._·_ (snd W.G) (n ℤ[ W.G ]· Q) (fst S.first d) ≡ W.square
    coordinates = let
        a = invEq (fst P.splitting) W.square
        deg = πₙ'Sⁿ-gen-by-idfun 6 (fst a)
        n = fst deg
      in n , snd a , cong (λ z → GroupStr._·_ (snd W.G) z (fst S.first (snd a)))
        (cong (n ℤ[ W.G ]·_) (sym (cong ∣_∣₂ (∘∙-idˡ q)))
        ∙ sym (homPresℤ· P.post ∣ idfun∙ (S₊∙ 7) ∣₂ n) ∙ cong (fst P.post) (sym (snd deg)))
        ∙ sym (P.formula (fst a) (snd a)) ∙ secEq (fst P.splitting) W.square

  module Compute (k : ℤ) (d₀ : π' 6 (S₊∙ 3))
    (expression : GroupStr._·_ (snd W.G) (k ℤ[ W.G ]· Q) (fst S.first d₀) ≡ W.square) where
    weight : abs k ≡ 2
    weight = sym (Nat.·-identityʳ (abs k)) ∙ cong (abs k *_) (sym (S.unit q chart))
      ∙ sym (abs· k (fst H Q)) ∙ cong abs (ℤ·≡· k (fst H Q) ∙ sym (homPresℤ· H Q k)
        ∙ sym (cong₂ (GroupStr._·_ (snd ℤGroup))
          refl (S.first-invariant d₀) ∙ GroupStr.·IdR (snd ℤGroup) _)
        ∙ sym (pres· (snd H) (k ℤ[ W.G ]· Q) (fst S.first d₀)) ∙ cong (fst H) expression) ∙ Four.whitehead-invariant

    abstract
      low : (v : S₊∙ 13 →∙ S₊∙ 6) →
        fst top (fst (Pre.With.At.by v (S₊∙ 4)) (fst S.first d₀)) ≡ U.1g
      low v = helper d₀
        where
        helper : (d : π' 6 (S₊∙ 3)) →
          fst top (fst (Pre.With.At.by v (S₊∙ 4)) (fst S.first d)) ≡ U.1g
        helper = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
          cong (fst top) (sym (cong ∣_∣₂ (suspend-composite-at 5 12 u v)))
            ∙ cong fst (tail ∣ u ∘∙ v ∣₂)

      high : (x : fst B) → fst top (fst A.post x) ≡ x
      high x = cong (fst top) (sym (A.formula x Y.1g
        ∙ cong (GroupStr._·_ (snd G) (fst A.post x)) (pres1 (snd E₃))
        ∙ GroupStr.·IdR (snd G) _)) ∙ cong fst (retEq e _)

      on-susp : (x : π' 13 (S₊∙ 6)) →
        fst top (fst post (fst (suspMapπ'Hom {A = S₊∙ 6} 12) x)) ≡ k ℤ[ B ]· fst (suspMapπ'Hom {A = S₊∙ 6} 12) x
      on-susp = ST.elim (λ _ → ST.isSetPathImplicit) λ v →
        let r = Pre.With.At.by v (S₊∙ 4)
            h = compGroupHom r top in
        cong (fst h) (sym expression) ∙ pres· (snd h) _ _
        ∙ cong₂ U._·_ (homPresℤ· h Q k ∙ cong (k ℤ[ B ]·_) (high ∣ suspMap 12 v ∣₂)) (low v)
        ∙ U.·IdR _

      twice : (x : fst B) → fst top (fst post (pos 2 ℤ[ B ]· x)) ≡ k ℤ[ B ]· (pos 2 ℤ[ B ]· x)
      twice x = T.rec (U.is-set _ _) (λ { (v , t) →
        cong (fst (compGroupHom post top)) (sym t) ∙ on-susp v ∙ cong (k ℤ[ B ]·_) t })
        (J.ToSeven.twice x)

  module Result = Compute (fst coordinates) (fst (snd coordinates)) (snd (snd coordinates))

  positive : (x : fst B) (d : ℤ) → d ℤ[ B ]· x ≡ U.1g → pos (abs d) ℤ[ B ]· x ≡ U.1g
  positive x (pos _) p = p
  positive x (Cubical.Data.Int.negsuc n) p = sym (GroupTheory.invInv B _)
    ∙ cong U.inv (sym (ℤ·-negsuc B n x) ∙ p) ∙ GroupTheory.inv1g B

  pre = [_∣_]-pre {n = 3} {m = 3} (idfun∙ W.X) (idfun∙ W.X)
  fold-to-pre : (x : join (Cubical.HITs.Sn.S₊ 3) (Cubical.HITs.Sn.S₊ 3))
    → fold⋁ (M.J₂.W x) ≡ fst pre x
  fold-to-pre (inl x) = refl
  fold-to-pre (inr x) = refl
  fold-to-pre (push a b i) j = helper j i
    where
    helper : cong (fold⋁ ∘ M.J₂.W) (push a b) ≡ (σS b ∙ refl) ∙ σS a ∙ refl
    helper = cong-∙∙ fold⋁ _ _ _ ∙ doubleCompPath≡compPath _ _ _
      ∙ cong₂ _∙_ (rUnit _) (sym (lUnit (σS a)) ∙ rUnit (σS a))

abstract
  compare : (x : fst B) → fst (M.Q.fib→A 13) (fst (π'∘∙Hom 13 M.rim) x) ≡ fst post x
  compare = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
    pointed (isConnectedSubtr 3 2 (sphereConnected 4)) _ _ (funExt λ s →
      fold-to-pre (sphere→Join 3 3 (fst u s)))

  kernel : (x : fst B) → fst top (fst post x) ≡ U.1g → pos 4 ℤ[ B ]· x ≡ U.1g
  kernel x p = multiply B x 2 2 ∙ cong (λ n → pos n ℤ[ B ]· (pos 2 ℤ[ B ]· x))
      (sym Result.weight)
    ∙ positive (pos 2 ℤ[ B ]· x) (fst coordinates)
      (sym (Result.twice x) ∙ homPresℤ· (compGroupHom post top) x (pos 2)
        ∙ cong (pos 2 ℤ[ B ]·_) p ∙ rUnitℤ· B (pos 2))
