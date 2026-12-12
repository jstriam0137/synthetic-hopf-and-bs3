{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.MooreColumns where

-- Bounds at π₉ for arbitrary pairs of cells in dimensions (5,6)
-- and (7,8). The attachment degrees do not enter the estimates.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.FiniteFamilyBound
open import StemThree.GroupImageBound using (extension)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.JamesFibre using (Map; Chart)
open import StemSeven.JamesThirdStem using (EtaOnto)
open import StemSeven.CircleExponents using (Exponent)
open import StemSeven.TorsionTransfer using (module Torsion)
import StemSeven.MooreLow as Low
import StemSeven.MooreCone as Cone

Third : Type₀
Third = ImageBound 3 (pos 8 ℤ[ π'Gr 7 (S₊∙ 5) ]·_)

private
  at : {A : Type₀} {a : A} → isConnected 2 A → Exponent 2 (π'Gr 8 (A , a)) →
    (b : A) → Exponent 2 (π'Gr 8 (A , b))
  at {A} {a} conn e b = Tr.rec (isPropΠ (λ _ → GroupStr.is-set (snd (π'Gr 8 (A , b))) _ _))
    (λ p → subst (λ x → Exponent 2 (π'Gr 8 (A , x))) p e) (fst (isConnectedPath 1 conn a b))

  module Six (f : S₊ 5 → S₊ 5) where
    open Cone.On 4 f
    G = π'Gr 8 Y
    module M = Torsion G (π'-comm 7 {A = Y})
    test = compGroupHom (M.scale 8) ∂

    abstract
      short : Third → ImageBound 3 (fst test)
      short b = image-via (fst test) (λ v → fst R (pos 8 ℤ[ π'Gr 7 (S₊∙ 5) ]· v))
        (λ x → T.map (λ { (v , p) → v , homPresℤ· R v (pos 8)
          ∙ cong (pos 8 ℤ[ π'Gr 7 Q.fib ]·_) p ∙ sym (homPresℤ· ∂ x (pos 8)) })
          (cover (0 , refl) (fst ∂ x))) (image-postcompose (pos 8 ℤ[ π'Gr 7 (S₊∙ 5) ]·_) (fst R) b)

      vanish : Exponent 2 (π'Gr 8 X) → (x : fst G) → isInKer test x →
        isInKer (M.scale 16) x
      vanish e x p = multiply G x 2 8 ∙ Low.send 2 push e _ (exact _ p)

      bound : Third → Exponent 2 (π'Gr 8 X) → ImageBound 3 (pos 16 ℤ[ G ]·_)
      bound b e = extension (M.scale 16) test {m = 3} {n = 1} (short b)
        (λ l h → T.∣ (λ _ → fzero) , (λ i j _ →
          vanish e (fst (h i)) (snd (h i)) ∙ sym (vanish e (fst (h j)) (snd (h j)))) ∣₁)

  module Eight (f : S₊ 7 → S₊ 7) where
    open Cone.On 6 f
    G = π'Gr 8 Y

    abstract
      four : Exponent 4 G
      four x = multiply G x 2 2 ∙ Low.send 2 push
        (at (isConnectedSubtr 2 6 (sphereConnected 7)) Low.nine-seven (f (ptSn 7)))
        _ (exact _ (homPresℤ· ∂ x (pos 2)
          ∙ Low.send 2 R Low.eight-seven _ (cover (4 , refl) (fst ∂ x))))

abstract
  six : (q : Map) (s : Chart q) → EtaOnto → Third → (f : S₊ 5 → S₊ 5) →
    ImageBound 3 (pos 16 ℤ[ π'Gr 8 (P.cofib∙ f) ]·_)
  six q s eta b f = Six.bound f b (at (isConnectedSubtr 2 4 (sphereConnected 5))
    (Low.On.nine-five q s eta) (f (ptSn 5)))

  eight : (f : S₊ 7 → S₊ 7) → Exponent 4 (π'Gr 8 (P.cofib∙ f))
  eight = Eight.four
