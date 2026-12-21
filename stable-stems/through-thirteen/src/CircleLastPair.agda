{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CircleLastPair where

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

open import Cubical.Foundations.Equiv using (_≃_; compEquiv; idEquiv; invEquiv)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.Nat.Order using (pred-≤-pred)
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
open import Cubical.Data.Int.Base using (ℤ)
open import Cubical.Algebra.Group.ZAction using (rUnitℤ·ℤ)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
import Cubical.HITs.Truncation as Tr
open import HopfStable.Connectivity using (connected-pi'-contractible)
open import StemSeven.PairCollapse using (pair)
open import StemSeven.NineRunExcision using (quotient; up)
open import StemThree.CyclicPower using (module Generated)
open import StemThree.CyclicCoordinateBound using (modulo)
open import CyclicInvolutions using (Cyclic)
open import EightIncidence using (Model)
import CirclePairBounds as B
import CircleAssembly
import LongMoorePairs as Old

abstract
  move : {A : Type₀} (Y : Pointed₀) → A ≃ typ Y → isConnected 2 (typ Y) →
    Cyclic (π'Gr 27 Y) → (a : A) → Cyclic (π'Gr 27 (A , a))
  move Y e c p = subst (λ X → (x : X) → Cyclic (π'Gr 27 (X , x))) (sym (ua e))
    (λ y → Tr.rec T.squash₁ (λ q → subst (λ z → Cyclic (π'Gr 27 (typ Y , z))) q p)
      (fst (isConnectedPath 1 c (pt Y) y)))

module Based (u : S₊ 15 → S₊ 15) where
  module A = B.Eight.A u
  open A using (G; b; module Z)
  unit = ST.∣ idfun∙ (S₊∙ 28) ∣₂
  t = fst b unit
  module At (per : pos 8 ℤ[ G ]· t ≡ Z.1g) where
    module R = Generated G t 7 per
    red = compGroupHom (modulo 7) R.hom
    abstract
      less : (k : ℤ) → k ℤ[ G ]· t ≡ fst red k
      less k = sym (cong (fst red) (sym (rUnitℤ·ℤ k)) ∙ homPresℤ· red (pos 1) k
        ∙ cong (k ℤ[ G ]·_) (Z.·IdR t))

      top : Cyclic G
      top = T.∣ t , (λ x → T.map (λ { (v , p) →
        let k , e = πₙ'Sⁿ-gen-by-idfun 27 v
            j = fst (modulo 7) k in
        fst j , pred-≤-pred (<ᵗ→< {n = fst j} {m = 8} (snd j)) ,
          sym (Z.·IdR x) ∙ sym p ∙ cong (fst b) e ∙ homPresℤ· b unit k ∙ less k })
        (A.L.lift-bottom 1 (λ y _ → isContr→isProp
          (connected-pi'-contractible {A = S₊∙ 28} 26 (sphereConnected 28)) _ _) x)) ∣₁

  cyclic : B.Incidence 14 u 8 → Cyclic G
  cyclic = T.rec T.squash₁ (λ { (p , d) → At.top (B.Eight.Based.B.low u p d unit) })

module On (s : Model) where
  module L = CircleAssembly.On.A₈ s
  open Model s using (earlier; a₁₅)
  import SevenIncidence as Seven
  open Seven.Long earlier using (a₁₄)

  abstract
    cyclic : Cyclic (π'Gr 27 L.E.Y)
    cyclic = move L.Y (compEquiv (quotient 13 L.f (pair a₁₄ a₁₅))
      (invEquiv (quotient 13 L.g (idEquiv _))))
      (isConnectedSubtr 2 3 (Old.bottom 23 (up 13 L.g))) (Based.cyclic L.g (Model.pointed s)) (pt L.E.Y)
