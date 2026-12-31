{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthJamesDescent where

-- At π₁₉(S⁵) the James value has odd order. Modulo doubles
-- the bottom inclusion therefore accounts for every class.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import StemThree.TwoPrimaryReadout using (multiply)

private module HalvesInImage where
  -- An exact comparison with a 2-divisible error group. A finite
  -- bound on the 2-part of A lets us take halves inside im d.
  open import Cubical.Data.Nat using (ℕ; zero; suc; _^_; _·_)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemSeven.TorsionTransfer using (two)
  open IsGroupHom

  module At {A V W : Group₀} (d : GroupHom V W) (p : GroupHom W A)
    (exact : (x : fst W) → isInKer p x → isInIm d x)
    (zero-map : (x : fst V) → isInKer p (fst d x))
    (halves : (x : fst W) → T.∥ Σ[ v ∈ fst W ] pos 2 ℤ[ W ]· v ≡ x ∥₁)
    (k r : ℕ) (period : (a : fst A) → pos (suc (2 · r)) ℤ[ A ]· (pos (2 ^ k) ℤ[ A ]· a) ≡ GroupStr.1g (snd A)) where
    private
      module X = GroupStr (snd A)
      module Y = GroupStr (snd W)
      u = suc (2 · r)
      n = 2 ^ k
      abstract
        divide : (l : ℕ) (x : fst W) → T.∥ Σ[ v ∈ fst W ] pos (2 ^ l) ℤ[ W ]· v ≡ x ∥₁
        divide zero x = T.∣ x , Y.·IdR _ ∣₁
        divide (suc l) x = T.rec T.squash₁ (λ { (v , t) → T.map (λ { (w , q) → w ,
          multiply W w 2 (2 ^ l) ∙ cong (pos 2 ℤ[ W ]·_) q ∙ t }) (divide l v) }) (halves x)

    abstract
      annihilate : (x : fst W) → pos u ℤ[ A ]· fst p x ≡ X.1g
      annihilate x = T.rec (X.is-set _ _) (λ { (w , t) →
        cong (pos u ℤ[ A ]·_) (cong (fst p) (sym t) ∙ homPresℤ· p w (pos n))
        ∙ period (fst p w) }) (divide k x)

      lift-half : (x : fst V) → T.∥ Σ[ v ∈ fst V ] pos 2 ℤ[ W ]· fst d v ≡ fst d x ∥₁
      lift-half x = T.rec T.squash₁ (λ { (v , t) →
        T.map (λ { (w , q) → w , cong (pos 2 ℤ[ W ]·_) q ∙ t })
          (exact v (sym (snd (two r) A (fst p v) (annihilate v))
            ∙ cong (pos (suc r) ℤ[ A ]·_) (sym (homPresℤ· p v (pos 2))
              ∙ cong (fst p) t ∙ zero-map x) ∙ rUnitℤ· A (pos (suc r)))) }) (halves (fst d x))

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; bot□)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isInIm; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import SevenFibreHopf using (module Adj)
open import LoopDetection using (Mod)
open import FibreCohomology using (fibre)
open import FiveFibre using (James; Agreement)
import FiveFibreCore
import FiveRestriction as R
import FiveColumns
import JamesSixteen
import JamesEighteen as J
import JamesCube as Cube
import NineJamesDetection as Detection
import ThirteenLow as Low
import ThirteenBottomComplete as Five
import TenthUnstable as Nine
import FifthJamesCount as Count

import FiveJames
import Cubical.Data.Empty
open IsGroupHom
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)

A = π'Gr 16 (S₊∙ 4)
B = π'Gr 17 (S₊∙ 5)
C = π'Gr 18 (S₊∙ 5)
Y = π'Gr 18 (S₊∙ 9)
E = suspMapπ'Hom {A = S₊∙ 4} 17

private
  module X = GroupStr (snd A)
  module P = GroupStr (snd C)
  module Q = GroupStr (snd Cube.Y)
  module L = GroupStr (snd Y)
  module U = Adj (S₊∙ 4) 17 using (adj; down; up)
  module V = Adj (S₊∙ 8) 17 using (adj; down; up)
  module D = Adj (S₊∙ 4) 16 using (adj; up)
  module Size = Count.On Low.seventeen-four using (module At; exponent)

H : James → GroupHom C Y
H h = compGroupHom U.down (compGroupHom (π'∘∙Hom 17 h) V.up)

module At (h : James) (p : Agreement h) where
  module I₀ = FiveFibre.On h p using (connected; j)
  private
    module F = π'LES h
    module G = π'LES I₀.j
  d = compGroupHom V.down (F.B→fib 16)
  private
    W = π'Gr 16 G.fib
    i = G.A→B 16
    π = G.fib→A 16
    module Lifts = J.On h p using (killed)
    abstract
      acyclic : Mod 2 G.fib 17
      acyclic Z two = fibre (fst I₀.j) (isConnectedSubtr 3 2 (FiveFibreCore.Outer.connected h)) Z 17
        (isEquiv→isEmbedding (R.restriction (fst h) refl (fst I₀.j) (λ _ → refl) Z 18
          (J.Through.embedding (fst h) Z (FiveColumns.On.eight h p Z two)
            (FiveColumns.On.twelve h p Z two) (JamesSixteen.On.sixteen h p Z two)))) (pt F.fib)

      halves : (x : fst W) → T.∥ Σ[ v ∈ fst W ] pos 2 ℤ[ W ]· v ≡ x ∥₁
      halves = Detection.For.halves G.fib (isConnectedSubtr 4 3 I₀.connected) 14 acyclic

    module Lifted = HalvesInImage.At (G.B→fib 16) π
      (G.Ker-fib→A⊂Im-B→fib 16)
      (λ v → G.Im-B→fib⊂Ker-fib→A 16 _ T.∣ v , refl ∣₁) halves 3 1
      (λ x → sym (multiply A x 3 8) ∙ Size.exponent x) using (annihilate; lift-half)

    abstract
      bottom : (x : fst A) → isInKer i x → pos 3 ℤ[ A ]· x ≡ X.1g
      bottom x r = T.rec (X.is-set _ _) (λ { (v , t) →
        cong (pos 3 ℤ[ A ]·_) (sym t) ∙ Lifted.annihilate v }) (G.Ker-A→B⊂Im-fib→A 16 x r)

      square : (x : fst A) → fst J.E x ≡ fst D.up (fst (F.fib→A 16) (fst i x))
      square = S.elim (λ _ → S.isSetPathImplicit) λ u →
        cong S.∣_∣₂ (bot□ {A = S₊∙ 4} 16 u)
        ∙ cong (fst D.up) (cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

      edge : (x : fst A) → isInKer J.E x → isInIm d (fst i x)
      edge x r = T.map (λ { (v , t) → fst V.up v ,
        cong (fst (F.B→fib 16)) (Iso.ret (fst V.adj) v) ∙ t })
        (F.Ker-fib→A⊂Im-B→fib 16 _ (isoFunInjective (fst D.adj) _ _
          (sym (square x) ∙ r ∙ sym (pres1 (snd D.up)))))

      live : (c : fst B) → fst (J.H h) c ≡ Cube.q → fst (J.H h) (pos 3 ℤ[ B ]· c) ≡ Q.1g → Cubical.Data.Empty.⊥
      live c r t = Cube.live (sym (homPresℤ· (J.H h) c (pos 3)
        ∙ cong (pos 3 ℤ[ Cube.Y ]·_) r
        ∙ cong (Cube.q Q.·_) (cong (Cube.q Q.·_) (Q.·IdR Cube.q) ∙ Cube.twice)
        ∙ Q.·IdR Cube.q) ∙ t)

      killed : (x : fst C) → isInKer d (fst (H h) x)
      killed x = F.Im-A→B⊂Ker-B→fib 16 _ T.∣ fst U.down x ,
        sym (Iso.ret (fst V.adj) (fst (F.A→B 17) (fst U.down x))) ∣₁

    module With (c : fst B) (r : fst (J.H h) c ≡ Cube.q) where
      module Table = Size.At Five.eighteen-five Nine.nineteen-nine
        (π'-comm 15 {A = S₊∙ 4}) (π'-comm 16 {A = S₊∙ 5}) J.E i d bottom edge
        (J.H h) Lifts.killed c (live c r)

  abstract
    boundary : (v : fst Y) → isInKer d v → pos 3 ℤ[ Y ]· v ≡ L.1g
    boundary v t = T.rec (L.is-set _ _) (λ { (c , r , _) → With.Table.kernel c r v t })
      (Cube.At.realize h p)
    triple : (x : fst C) → isInKer (H h) (pos 3 ℤ[ C ]· x)
    triple x = homPresℤ· (H h) x (pos 3) ∙ boundary _ (killed x)

  private
    j₁ = G.A→B 17
    δ = G.B→fib 16
    proj = compGroupHom (F.fib→A 17) U.up
    R₁ = π'Gr 17 F.fib
    module R₀ = GroupStr (snd R₁)
    module W₀ = GroupStr (snd W)

    abstract
      triangle : (a : fst (π'Gr 17 (S₊∙ 4))) → fst E a ≡ fst proj (fst j₁ a)
      triangle = S.elim (λ _ → S.isSetPathImplicit) λ u →
        cong S.∣_∣₂ (bot□ {A = S₊∙ 4} 17 u)
        ∙ cong (fst U.up) (cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

      represent : (x : fst C) → isInKer (H h) x → isInIm proj x
      represent x q = T.map (λ { (v , t) → v , cong (fst U.up) t ∙ Iso.sec (fst U.adj) x })
        (F.Ker-A→B⊂Im-fib→A 17 (fst U.down x)
          (isoFunInjective (fst V.adj) _ _ (q ∙ sym (pres1 (snd V.up)))))

      subtract-half : (v : fst R₁) → T.∥ Σ[ u ∈ fst C ] isInIm E (fst proj v P.· P.inv (pos 2 ℤ[ C ]· u)) ∥₁
      subtract-half v = T.map (λ { (w , t) → fst proj w ,
        T.map (λ { (a , r) → a , triangle a ∙ cong (fst proj) r
          ∙ pres· (snd proj) v _
          ∙ cong (fst proj v P.·_) (presinv (snd proj) (pos 2 ℤ[ R₁ ]· w)
            ∙ cong P.inv (homPresℤ· proj w (pos 2))) })
          (G.Ker-B→fib⊂Im-A→B 16 (v R₀.· R₀.inv (pos 2 ℤ[ R₁ ]· w))
            (pres· (snd δ) v _ ∙ cong (fst δ v W₀.·_) (presinv (snd δ) (pos 2 ℤ[ R₁ ]· w)
              ∙ cong W₀.inv (homPresℤ· δ w (pos 2) ∙ t)) ∙ W₀.·InvR _)) })
        (Lifted.lift-half v)

  abstract
    decompose : (x : fst C) → T.∥ Σ[ u ∈ fst C ] isInIm E ((pos 3 ℤ[ C ]· x) P.· P.inv (pos 2 ℤ[ C ]· u)) ∥₁
    decompose x = T.rec T.squash₁ (λ { (v , r) → subst (λ y →
      T.∥ Σ[ u ∈ fst C ] isInIm E (y P.· P.inv (pos 2 ℤ[ C ]· u)) ∥₁) r (subtract-half v) })
      (represent _ (triple x))

module ModTwo {Z : Group₀} (f : GroupHom C Z)
  (two : (x : fst C) → pos 2 ℤ[ Z ]· fst f x ≡ GroupStr.1g (snd Z)) where
  private module Y₀ = GroupStr (snd Z)
  abstract
    descend : (x : fst C) → isInIm (compGroupHom E f) (fst f x)
    descend x = T.rec T.squash₁ (λ { (h , p) → T.rec T.squash₁ (λ { (u , r) →
      T.map (λ { (a , t) → a , cong (fst f) t ∙ pres· (snd f) _ _
        ∙ cong₂ Y₀._·_ (homPresℤ· f x (pos 3)
          ∙ cong (fst f x Y₀.·_) (two x) ∙ Y₀.·IdR _)
          (presinv (snd f) (pos 2 ℤ[ C ]· u)
            ∙ cong Y₀.inv (homPresℤ· f u (pos 2) ∙ two u) ∙ GroupTheory.inv1g Z)
        ∙ Y₀.·IdR _ }) r }) (At.decompose h p x) }) FiveJames.extension
