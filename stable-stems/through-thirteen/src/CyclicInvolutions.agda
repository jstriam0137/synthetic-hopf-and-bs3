{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicInvolutions where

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

-- A cyclic upper term contributes at most two labels to the
-- involutions in any image. Take the cokernel of the lower image
-- before applying the constructive cyclic-subquotient argument.
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemSeven.JamesCyclicImage using (module Argument)
open import StemSeven.JamesResidual using (module Cokernel)
open import StemThree.GroupImageBound using (extension; kernel-read)

Cyclic : Group₀ → Type₀
Cyclic G = T.∥ Σ[ t ∈ fst G ] ((x : fst G) →
  T.∥ Σ[ m ∈ ℕ ] (m ≤ 7) × (x ≡ pos m ℤ[ G ]· t) ∥₁) ∥₁

module Along {D A B G : Group₀} (c : Comm G) (i : GroupHom D A)
  (q : GroupHom A B) (exact : (x : fst A) → isInKer q x → isInIm i x)
  (h : GroupHom A G) where
  module V = GroupStr (snd G)
  module N = Torsion G c 2
  module P = Cokernel (compGroupHom i h) c
  module U = GroupStr (snd P.Q)
  d = compGroupHom h N.scale
  H = kerGroup d
  forget : GroupHom H A
  fst forget = fst
  snd forget = makeIsGroupHom (λ _ _ → refl)
  source = compGroupHom forget q
  output = compGroupHom forget h
  quotient = compGroupHom output P.project

  abstract
    vanishes : (x : fst H) → isInKer source x → isInKer quotient x
    vanishes (x , _) p = P.kills _ (T.map (λ { (v , t) → v , cong (fst h) t }) (exact x p))

    twice : (x : fst H) → fst quotient x U.· fst quotient x ≡ U.1g
    twice (x , p) = sym (pres· (snd P.project) _ _)
      ∙ cong (fst P.project) (cong (fst h x V.·_) (sym (V.·IdR _)) ∙ p)
      ∙ pres1 (snd P.project)

  module M = Argument.Given source quotient vanishes twice

  abstract
    small : Cyclic B → (n : ℕ) → ImageBound n (fst h ∘ fst i) → ImageBound (2 · n) (fst output)
    small top n low = extension output quotient {m = 2} {n = n}
      (T.rec (isPropImageBound 2 (fst quotient)) (λ { (t , cover) → M.bound 7 t (cover ∘ fst source) }) top)
      (image-via (kernel-read output quotient) (fst h ∘ fst i)
        (λ { (x , p) → P.kernel (fst output x) p }) low)
