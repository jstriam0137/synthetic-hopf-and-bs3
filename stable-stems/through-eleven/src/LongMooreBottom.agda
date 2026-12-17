{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LongMooreBottom where

-- In degree seventeen the bottom pair (9,10) contributes at most
-- the three-primary subgroup of the seventh stem, for any incidence.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; ·-comm)
open import Cubical.Data.Nat.Mod using (_mod_; quotient_/_; ≡remainder+quotient)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Int using (pos+)
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemSeven.CircleExponents using (Exponent)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound
open import StemThree.BoundTransfers using (fin-bound; image-precompose)
open import StemThree.GroupImageBound using (extension)
open import StemThree.TwoPrimaryReadout using (multiply)

open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Foundations.Equiv using (idEquiv)
open import StemSeven.NineRunExcision using (move-exp)
import StemSeven.MooreLow as Low
import StemSeven.MooreCone as Cone
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
import Cubical.Algebra.Group.Instances.IntMod
import HopfKernel.AttachmentKernel

A = π'Gr 15 (S₊∙ 9)
module Core (e : GroupEquiv (ℤGroup/ 240) A) where
  module C = Chart 239 A e
  module M = GroupStr (snd A)
  u = pos 80 ℤ[ A ]· C.generator

  abstract
    reduce : (a : ℕ) → pos a ℤ[ A ]· u ≡ pos (a mod 3) ℤ[ A ]· u
    reduce a = cong (λ n → pos n ℤ[ A ]· u) (sym (≡remainder+quotient 3 a))
      ∙ cong (_ℤ[ A ]· u) (pos+ (a mod 3) (3 Cubical.Data.Nat.· k))
      ∙ distrℤ· A u (pos (a mod 3)) (pos (3 Cubical.Data.Nat.· k))
      ∙ cong (pos (a mod 3) ℤ[ A ]· u M.·_)
        (cong (λ n → pos n ℤ[ A ]· u) (·-comm 3 k) ∙ multiply A u k 3
          ∙ cong (pos k ℤ[ A ]·_) (sym (multiply A C.generator 3 80) ∙ C.period _)
          ∙ rUnitℤ· A (pos k)) ∙ M.·IdR _
      where
      k : ℕ
      k = quotient a / 3

    small : ImageBound 3 (pos 80 ℤ[ A ]·_)
    small = image-via {C = Cubical.Data.Fin.Base.Fin 3} (pos 80 ℤ[ A ]·_) (λ i → pos (fst i) ℤ[ A ]· u) (λ x →
      let k = fst (invEq (fst e) x) in T.∣ Cubical.Algebra.Group.Instances.IntMod.ℤ→Fin 2 (pos k) ,
      sym (reduce k) ∙ sym (multiply A C.generator k 80)
      ∙ cong (λ n → pos n ℤ[ A ]· C.generator) (·-comm k 80) ∙ multiply A C.generator 80 k
      ∙ cong (pos 80 ℤ[ A ]·_) (C.generates x) ∣₁) (source-bound (λ i → pos (fst i) ℤ[ A ]· u) (fin-bound 3))

module On (e : GroupEquiv (ℤGroup/ 240) A) (base : Exponent 2 (π'Gr 16 (S₊∙ 9))) (f : S₊ 9 → S₊ 9) where
  open Cone.On 8 f
  G = π'Gr 16 Y
  module D = Torsion G (π'-comm 15 {A = Y})
  r = π'∘∙Hom 15 rim
  δ = Q.B→fib 15
  test = compGroupHom (D.scale 80) δ

  abstract
    short : ImageBound 3 (fst test)
    short = image-via (fst test) (λ v → fst r (pos 80 ℤ[ A ]· v))
      (λ x → T.map (λ { (v , p) → v , homPresℤ· r v (pos 80)
        ∙ cong (pos 80 ℤ[ π'Gr 15 Q.fib ]·_) p ∙ sym (homPresℤ· δ x (pos 80)) })
        (HopfKernel.AttachmentKernel.post-surjective 15 rim connected (fst δ x)))
      (image-postcompose (pos 80 ℤ[ A ]·_) (fst r) (Core.small e))

    vanish : (x : fst G) → fst test x ≡ 1π' 16 → pos 160 ℤ[ G ]· x ≡ 1π' 17
    vanish x p = multiply G x 2 80 ∙ Low.send 2 (Q.A→B 16)
      (move-exp 16 2 (idEquiv _) (isConnectedSubtr 2 8 (sphereConnected 9))
        (Cubical.HITs.Sn.ptSn 9) base (f (Cubical.HITs.Sn.ptSn 9))) _ (Q.Ker-B→fib⊂Im-A→B 15 _ p)

    bound : ImageBound 3 (pos 160 ℤ[ G ]·_)
    bound = extension (D.scale 160) test {m = 3} {n = 1} short
      (λ l h → T.∣ (λ _ → fzero) , (λ i j _ →
        vanish (fst (h i)) (snd (h i)) ∙ sym (vanish (fst (h j)) (snd (h j)))) ∣₁)
