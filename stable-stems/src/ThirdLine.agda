{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdLine where

-- The specific third-stem class from the projective obstruction dies
-- on the suspended bottom line of CP³, before any localization.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; lCancel; assoc; rUnit; rCancel)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; isConnectedPathSⁿ)
open import Cubical.HITs.Susp using (Susp; Susp∙; merid; north; south; suspFun; toSusp; congSuspEquiv)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; isSurjectiveSuspMap; botᵣ)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.ProjectiveExtension using (module CP; line; total; basis; power; attach; obs)
open import StemSeven.ProjectiveThree using (bottom; four)
open import StemSeven.EtaPre using (module With)
open import StemThree.TwoPrimaryReadout using (multiply)
import StemSeven.ThirdWitness as W

X = CP.HP 3
Y = Susp∙ X
L = typ (Ω Y)

inclusion : S₊ 2 → X
inclusion = bottom ∘ invEq line

mark : S₊∙ 3 →∙ Y
mark = suspFun inclusion , refl

private
  module Across (f : CP.HP 2 → L) (p : (x : CP.HP 1) → f (CP.inclusion 1 x) ≡ refl) where
    chart = CP.Successor.successor 1
    cell = P.Pushout (CP.projection 1) (λ _ → tt)
    g = f ∘ invEq chart
    base : (z : CP.HP 1) → g (P.inl z) ≡ refl
    base z = cong f (retEq chart (CP.inclusion 1 z)) ∙ p z

    quotient : cell → Susp (CP.Total 1)
    quotient (P.inl _) = north
    quotient (P.inr _) = south
    quotient (P.push a i) = merid a i

    r : Susp (CP.Total 1) → L
    r north = refl
    r south = g (P.inr tt)
    r (merid a i) = (sym (base (CP.projection 1 a)) ∙ cong g (P.push a)) i

    compare : (v : cell) → g v ≡ r (quotient v)
    compare (P.inl z) = base z
    compare (P.inr _) = refl
    compare (P.push a i) j = compPath-filler' (sym (base (CP.projection 1 a))) (cong g (P.push a)) j i

    sphere = congSuspEquiv (total 1)
    collapse : CP.HP 2 → S₊ 4
    collapse = fst sphere ∘ quotient ∘ fst chart
    factor : S₊ 4 → L
    factor = r ∘ invEq sphere

    triangle : (v : CP.HP 2) → f v ≡ factor (collapse v)
    triangle v = cong f (sym (retEq chart v)) ∙ compare (fst chart v)
      ∙ cong r (sym (retEq sphere (quotient (fst chart v))))

  cone : {A : Type₀} → (A → L) → Susp∙ A →∙ Y
  fst (cone f) north = north
  fst (cone f) south = north
  fst (cone f) (merid x i) = f x i
  snd (cone f) = refl

  e₃ = suspMapπ'Hom {A = S₊∙ 3} 3
  e₄ = suspMapπ'Hom {A = S₊∙ 4} 4
  abstract
    two : (x : π' 5 (S₊∙ 4)) → pos 2 ℤ[ π'Gr 4 (S₊∙ 4) ]· x ≡ 1π' 5
    two x = let E = e₃ in T.rec (ST.squash₂ _ _) (λ { (v , e) → subst (λ u →
      pos 2 ℤ[ π'Gr 4 (S₊∙ 4) ]· u ≡ 1π' 5) e
      (sym (homPresℤ· E v (pos 2)) ∙ cong (fst E) (four v) ∙ IsGroupHom.pres1 (snd E)) })
      (isSurjectiveSuspMap 1 x)

    killed : (g : S₊ 4 → L) (q : S₊ 5 → S₊ 4) →
      pos 2 ℤ[ π'Gr 5 Y ]· ST.∣ cone (g ∘ q) ∣₂ ≡ 1π' 6
    killed g q = Tr.rec (ST.squash₂ _ _) build
      (fst (isConnectedSubtr 1 3 (isConnectedPathSⁿ 3 (q (ptSn 5)) (ptSn 4))))
      where
      build : q (ptSn 5) ≡ ptSn 4 → pos 2 ℤ[ π'Gr 5 Y ]· ST.∣ cone (g ∘ q) ∣₂ ≡ 1π' 6
      build e = let E = e₄
                    H = π'∘∙Hom 5 (cone g)
        in cong (pos 2 ℤ[ π'Gr 5 Y ]·_) (cong ST.∣_∣₂
        (expand ∙ cong (cone g ∘∙_) (With.to-normal (q , e))))
        ∙ sym (homPresℤ· H (fst E ST.∣ q , e ∣₂) (pos 2)) ∙ cong (fst H)
          (sym (homPresℤ· E ST.∣ q , e ∣₂ (pos 2)) ∙ cong (fst E) (two ST.∣ q , e ∣₂)
            ∙ IsGroupHom.pres1 (snd E)) ∙ IsGroupHom.pres1 (snd H)
        where
        expand : cone (g ∘ q) ≡ cone g ∘∙ With.straight (q , e)
        expand k .fst north = north
        expand k .fst south = north
        expand k .fst (merid x i) = g (q x) i
        expand k .snd = rUnit refl k

  module At (w : W.Result) where
    inc = CP.inclusion 2
    unit = toSusp (X , inclusion (ptSn 2))
    twice : X → L
    twice z = unit z ∙ (unit z ∙ refl)
    a : CP.HP 2 → L
    a z = cong (fst mark) (fst w z)
    d : CP.HP 2 → L
    d z = a z ∙ sym (twice (inc z))

    on-line : (b : CP.HP 1) → cong (fst mark) (basis b) ≡ unit (bottom b)
    on-line b = cong-∙ (fst mark) (merid (fst line b)) (sym (merid (ptSn 2)))
      ∙ cong (λ z → merid (bottom z) ∙ sym (merid (inclusion (ptSn 2)))) (retEq line b)

    zero : (b : CP.HP 1) → d (CP.inclusion 1 b) ≡ refl
    zero b = cong (_∙ sym (twice (bottom b)))
      (cong (cong (fst mark)) (snd w b)
      ∙ cong-∙ (fst mark) (basis b) (power 1 (basis b))
      ∙ cong₂ _∙_ (on-line b) (cong-∙ (fst mark) (basis b) refl ∙ cong (_∙ refl) (on-line b)))
      ∙ rCancel _

    module A = Across d zero
    chart = CP.Successor.successor 2
    c = twice (invEq chart (P.inr tt))
    q : S₊ 5 → S₊ 4
    q = A.collapse ∘ attach 2

    rim : (x : S₊ 5) → twice (inc (attach 2 x)) ≡ c
    rim x = cong twice (sym (retEq chart (inc (attach 2 x)))
      ∙ cong (invEq chart) (P.push (invEq (total 2) x)))

    recover : (x : S₊ 5) → a (attach 2 x) ≡ A.factor (q x) ∙ c
    recover x = rUnit t ∙ cong (t ∙_) (sym (lCancel u)) ∙ assoc t (sym u) u
      ∙ cong₂ _∙_ (A.triangle (attach 2 x)) (rim x)
      where
      t = a (attach 2 x)
      u = twice (inc (attach 2 x))

    source = fst w ∘ attach 2
    shift : S₊ 4 → L
    shift x = (A.factor x ∙ c) ∙ sym (a (attach 2 (ptSn 5)))

    read : S₊∙ 6 →∙ S₊∙ 3
    read = botᵣ {A = S₊∙ 2} 5 ((λ x → source x ∙ sym (source (ptSn 5))) , rCancel (source (ptSn 5)))

    compare : mark ∘∙ read ≡ cone (shift ∘ q)
    compare k .fst north = north
    compare k .fst south = north
    compare k .fst (merid x i) = (cong-∙ (fst mark) (source x) (sym (source (ptSn 5)))
      ∙ cong (_∙ sym (a (attach 2 (ptSn 5)))) (recover x)) k i
    compare k .snd = rUnit refl (~ k)

    abstract
      vanishes : pos 2 ℤ[ π'Gr 5 Y ]· fst (π'∘∙Hom 5 mark) (obs 2 (fst w)) ≡ 1π' 6
      vanishes = cong (pos 2 ℤ[ π'Gr 5 Y ]·_) (cong ST.∣_∣₂ compare) ∙ killed shift q

abstract
  kills : fst (π'∘∙Hom 5 mark) W.element ≡ 1π' 6
  kills = let h = π'∘∙Hom 5 mark
              G = π'Gr 5 Y
    in T.rec (ST.squash₂ _ _) (λ w → cong (fst h) (W.agrees w)
    ∙ homPresℤ· h (obs 2 (fst w)) (pos 4)
    ∙ multiply G (fst h (obs 2 (fst w))) 2 2
    ∙ cong (pos 2 ℤ[ G ]·_) (At.vanishes w) ∙ rUnitℤ· G (pos 2)) W.build
