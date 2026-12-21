{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreCardinality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; ·-identityʳ; ·-comm; _∸_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; idGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound
open import StemThree.GroupImageBound using (extension-from-lift)
open import StemThree.TwoPrimaryReadout using (multiply)
open IsGroupHom

-- A two-cell Moore quotient contributes the lower cokernel and
-- the upper kernel. Both are measured on finite families.
open import HopfKernel.AttachmentKernel using (post-surjective)
open import CellObstruction using (pointed; Degree; module Arithmetic)
import StemSeven.MooreCone as Cone
import MooreIncidence as M

module At (m : ℕ) (u : S₊ (suc m) → S₊ (suc m))
  (r : 28 ≤ (suc (suc m) + suc m)) where
  open import Cubical.HITs.Susp using (suspFun)
  module P₀ = M.Pair m u
  module L = P₀.At 26 r
  open P₀ using (A; g)
  module O = Cone.On (suc m) (suspFun u)
  open L public using (G; H; b)
  module Q = O.Q
  module Z = GroupStr (snd G)
  module V = GroupStr (snd H)

  abstract
    combine : (i j : ℕ) → ImageBound i (fst b) →
      ((X : Type₀) (h : X → fst H) → ((x : X) → isInKer L.r (h x)) → ImageBound j h) →
      Bound (j · i) (fst G)
    combine i j low high = extension-from-lift idGroupHom L.δ (fst b)
      (image-via (fst L.δ) (fst L.a ∘ fst {B = isInKer L.r}) pull
       (image-postcompose fst (fst L.a) (high _ fst snd)))
      (Q.Ker-B→fib⊂Im-A→B 26) low
      where
      pull : (x : fst G) → T.∥ Σ[ v ∈ Σ[ y ∈ fst H ] isInKer L.r y ] fst L.a (fst v) ≡ fst L.δ x ∥₁
      pull x = T.map (λ { (v , t) → (v , L.square v ∙ cong (fst (Q.fib→A 26)) t
        ∙ Q.Im-B→fib⊂Ker-fib→A 26 _ T.∣ x , refl ∣₁) , t })
        (post-surjective 26 O.rim (isConnectedFun≤ _ _ _ r O.connected) (fst L.δ x))

  module DegreeMap (c : 1 ≤ ((m + suc m) ∸ 26)) (c' : 1 ≤ ((m + suc m) ∸ 25))
      (d : ℕ) (p : Degree (suc m) g d) where
    private
      post = π'∘∙Hom 27 g
      abstract
        zero : (x : π' 28 A) → fst b (fst post x) ≡ 1π' 28
        zero = ST.elim (λ _ → ST.isSetPathImplicit) λ v →
          pointed (O.bottom ∘∙ (g ∘∙ v)) T.∣ P.inl tt , funExt (λ z → sym (P.push (fst v z))) ∣₁

    abstract
      low : (v : π' 28 A) → pos d ℤ[ G ]· fst b v ≡ Z.1g
      low v = cong (λ j → pos j ℤ[ G ]· fst b v) (sym (fst (snd p)))
        ∙ Arithmetic.positive G (fst b v) (fst p) (sym (homPresℤ· b v (fst p))
          ∙ cong (fst b) (sym (M.Action.scale m 26 c g p v)) ∙ zero v)

      high : (v : fst H) → isInKer L.r v → pos d ℤ[ H ]· v ≡ V.1g
      high v z = cong (λ j → pos j ℤ[ H ]· v) (sym (fst (snd p)))
        ∙ Arithmetic.positive H v (fst p) (sym (M.Action.scale m 25 c' g p v) ∙ z)
